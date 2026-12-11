# paper_guard.ps1
# Prints one GO/HOLD line for the paper heartbeat. No writes.
# The paper cadence is DAILY, gated on real progress:
#   GO   when at least 24 hours have passed since the last mint
#        AND at least 10 counted run-lines have landed since that mint.
#   HOLD otherwise, with the numbers in the line.
# So a quiet day does not mint a thin version, and a busy day still waits
# for the daily boundary rather than publishing several times.

$repo = 'C:\Users\Admin\Desktop\decode\PvNP-Lean'
$ledger = Join-Path $repo 'record\TETHER_VPVNP_TRANSFER_RECORD.md'
$baseFile = Join-Path $repo 'record\scripts\paper_baseline.txt'
$latFile = Join-Path $repo 'record\scripts\zenodo_latest.txt'

if (-not (Test-Path $ledger)) { Write-Output 'HOLD no-ledger'; exit 0 }

$count = 0
foreach ($l in [System.IO.File]::ReadLines($ledger)) {
  if ($l -cmatch '^RUN (\d+[a-z]?)\s*-?\s*') { $count++ }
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

if ($hours -lt 24) {
  Write-Output ("HOLD cooldown new=$newRuns count=$count base=$base hours=$hours rec=$rec")
  exit 0
}
if ($newRuns -lt 10) {
  Write-Output ("HOLD thin-day new=$newRuns count=$count base=$base hours=$hours rec=$rec")
  exit 0
}
Write-Output ("GO daily new=$newRuns count=$count base=$base hours=$hours rec=$rec")
