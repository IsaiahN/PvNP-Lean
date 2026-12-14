param(
  [Parameter(Mandatory=$true)][string[]]$Targets,
  [Parameter(Mandatory=$true)][string]$BankPath,
  [double]$WsLimitGB = 40,
  [double]$FreeFloorGB = 12
)
$ErrorActionPreference = 'Stop'
$leanDir = 'C:\Users\Admin\Desktop\decode\PvNP-Lean\lean'
$logDir = Join-Path $leanDir 'scripts\buildlogs'
New-Item -ItemType Directory -Force -Path $logDir | Out-Null
foreach ($t in $Targets) {
  $safe = $t -replace '^LeanReceipts\.','' -replace '[\\/:*?"<>|]','_'
  $log = Join-Path $logDir $safe
  # skip if already banked (olean exists, nonzero, newer than source)
  $mod = $t -replace '^LeanReceipts\.',''
  $olean = Join-Path $leanDir ".lake\build\lib\lean\LeanReceipts\$mod.olean"
  $src = Join-Path $leanDir "LeanReceipts\$mod.lean"
  if ((Test-Path $olean) -and (Test-Path $src)) {
    $oi = Get-Item $olean; $si = Get-Item $src
    if ($oi.Length -gt 0 -and $oi.LastWriteTime -gt $si.LastWriteTime) {
      $skip = [pscustomobject]@{ Target=$t; Exit=0; ElapsedSec=0; PeakWsGB=0; MinFreeGB=0; KillReason=$null; OleanOk=$true; OleanDetail="SKIPPED (banked: olean=$($oi.Length)B at $($oi.LastWriteTime))" }
      $skip | ConvertTo-Json -Compress | Add-Content $BankPath
      Write-Output ($skip | ConvertTo-Json -Compress)
      continue
    }
  }
  $r = & "$PSScriptRoot\watch_build.ps1" -Target $t -LogPath $log -WsLimitGB $WsLimitGB -FreeFloorGB $FreeFloorGB
  $obj = $r | ConvertFrom-Json
  $ok = $false; $detail = ''
  if (Test-Path $olean) {
    $oi = Get-Item $olean
    if (Test-Path $src) { $si = Get-Item $src } else { $si = $null }
    if ($oi.Length -gt 0 -and ($null -eq $si -or $oi.LastWriteTime -gt $si.LastWriteTime)) { $ok = $true }
    $detail = "olean=$($oi.Length)B at $($oi.LastWriteTime)"
  } else { $detail = 'olean MISSING' }
  $obj | Add-Member -NotePropertyName OleanOk -NotePropertyValue $ok -Force
  $obj | Add-Member -NotePropertyName OleanDetail -NotePropertyValue $detail -Force
  $obj | ConvertTo-Json -Compress | Add-Content $BankPath
  Write-Output ($obj | ConvertTo-Json -Compress)
  if (-not $ok -or ($null -ne $obj.Exit -and $obj.Exit -ne 0) -or $obj.KillReason) {
    Write-Output "STOP after $t (OleanOk=$ok Exit=$($obj.Exit) Kill=$($obj.KillReason))"
    break
  }
}
