# paper_guard.ps1
# Prints one GO/HOLD line for the paper heartbeat. No writes.
# GO when EITHER (a) at least 40 counted run-lines have landed since the last
# mint, or (b) at least 96 hours have passed since the last mint and at least
# 20 run-lines landed. Plus a hard 48-hour cooldown after any mint.

$repo = 'C:\Users\Admin\Desktop\decode\PvNP-Lean'
$ledger = Join-Path $repo 'record\TETHER_VPVNP_TRANSFER_RECORD.md'
$baseFile = Join-Path $repo 'record\scripts\paper_baseline.txt'
$latFile = Join-Path $repo 'record\scripts\zenodo_latest.txt'

if (-not (Test-Path $ledger)) { Write-Output 'HOLD no-ledger'; exit 0 }

$count = 0
foreach ($l in [System.IO.File]::ReadLines($ledger)) {
  if ($l -match '^RUN\s+(\d+[a-z]?)') { $count++ }
}

$base = 0
if (Test-Path $baseFile) { [int]::TryParse((Get-Content $baseFile -TotalCount 1).Trim(), [ref]$base) | Out-Null }
$newRuns = $count - $base

# last mint age: paper_last_mint.txt is written by zenodo_mint.ps1 on success
$hours = 9999
$mintFile = Join-Path $repo 'record\scripts\paper_last_mint.txt'
if (Test-Path $mintFile) {
  $stamp = (Get-Content $mintFile -TotalCount 1).Trim()
  $dt = [datetime]::MinValue
  if ([datetime]::TryParse($stamp, [ref]$dt)) {
    $hours = [math]::Round(((Get-Date) - $dt).TotalHours, 1)
  }
}

$rec = ''
if (Test-Path $latFile) { $rec = (Get-Content $latFile -TotalCount 1).Trim() }

if ($hours -lt 48) {
  Write-Output ("HOLD cooldown new=$newRuns count=$count base=$base hours=$hours rec=$rec")
  exit 0
}
if ($newRuns -ge 40) {
  Write-Output ("GO volume new=$newRuns count=$count base=$base hours=$hours rec=$rec")
  exit 0
}
if ($hours -ge 96 -and $newRuns -ge 20) {
  Write-Output ("GO age new=$newRuns count=$count base=$base hours=$hours rec=$rec")
  exit 0
}
Write-Output ("HOLD threshold new=$newRuns count=$count base=$base hours=$hours rec=$rec")
