param(
  [Parameter(Mandatory=$true)][string]$Target,
  [Parameter(Mandatory=$true)][string]$LogPath,
  [double]$WsLimitGB = 40,
  [double]$FreeFloorGB = 12,
  [int]$IntervalSec = 3
)
$ErrorActionPreference = 'Stop'
$leanDir = 'C:\Users\Admin\Desktop\decode\PvNP-Lean\lean'
$sw = [System.Diagnostics.Stopwatch]::StartNew()
$outFile = "$LogPath.out"
$errFile = "$LogPath.err"
$p = Start-Process -FilePath 'lake' -ArgumentList @('build', $Target) `
  -WorkingDirectory $leanDir -NoNewWindow -PassThru `
  -RedirectStandardOutput $outFile -RedirectStandardError $errFile
$peakWs = 0.0
$minFree = [double]::MaxValue
$killReason = $null
while (-not $p.HasExited) {
  $leanProcs = Get-Process -Name lean -ErrorAction SilentlyContinue
  $ws = 0.0
  if ($leanProcs) { $ws = [double](($leanProcs | Measure-Object -Property WorkingSet64 -Sum).Sum) / 1GB }
  $free = [double](Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory / 1MB
  if ($ws -gt $peakWs) { $peakWs = $ws }
  if ($free -lt $minFree) { $minFree = $free }
  if ($ws -gt $WsLimitGB) { $killReason = "working set $([math]::Round($ws,2)) GB > $WsLimitGB GB"; break }
  if ($free -lt $FreeFloorGB) { $killReason = "free RAM $([math]::Round($free,2)) GB < $FreeFloorGB GB"; break }
  Start-Sleep -Seconds $IntervalSec
  $p.Refresh()
}
if ($killReason) {
  Get-Process -Name lean -ErrorAction SilentlyContinue | Stop-Process -Force -ErrorAction SilentlyContinue
  if (-not $p.HasExited) { Stop-Process -Id $p.Id -Force -ErrorAction SilentlyContinue }
  Start-Sleep -Seconds 2
}
$sw.Stop()
$exit = if ($p.HasExited) { $p.ExitCode } else { -999 }
$obj = [pscustomobject]@{
  Target=$Target; Exit=$exit; ElapsedSec=[math]::Round($sw.Elapsed.TotalSeconds,1);
  PeakWsGB=[math]::Round($peakWs,2); MinFreeGB=[math]::Round($minFree,2); KillReason=$killReason
}
$obj | ConvertTo-Json -Compress | Set-Content "$LogPath.json"
$obj | ConvertTo-Json -Compress
