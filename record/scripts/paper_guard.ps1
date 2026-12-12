# paper_guard.ps1
# Prints one GO/HOLD line for the paper heartbeat. No writes.
# The paper cadence is DAILY, gated on real progress:
#   GO   when at least 24 hours have passed since the last mint
#        AND at least 10 new run-lines have landed since that mint.
#   HOLD otherwise, with the numbers in the line.
# The progress counter is the ledger's MAX RUN NUMBER minus the baseline
# (corrected 2026-12-12: a row COUNT drifts when collision rows are relabeled,
# which once produced new=-5; the max run number is stable under relabels).

$repo = 'C:\Users\Admin\Desktop\decode\PvNP-Lean'
$ledger = Join-Path $repo 'record\TETHER_VPVNP_TRANSFER_RECORD.md'
$baseFile = Join-Path $repo 'record\scripts\paper_baseline.txt'
$latFile = Join-Path $repo 'record\scripts\zenodo_latest.txt'

if (-not (Test-Path $ledger)) { Write-Output 'HOLD no-ledger'; exit 0 }

$max = 0
foreach ($l in [System.IO.File]::ReadLines($ledger)) {
  if ($l -cmatch '^RUN (\d+) ') { $v = [int]$Matches[1]; if ($v -gt $max) { $max = $v } }
}

$base = 0
if (Test-Path $baseFile) { [int]::TryParse((Get-Content $baseFile -TotalCount 1).Trim(), [ref]$base) | Out-Null }
$newRuns = $max - $base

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
  Write-Output ("HOLD cooldown new=$newRuns max=$max base=$base hours=$hours rec=$rec")
  exit 0
}
if ($newRuns -lt 10) {
  Write-Output ("HOLD thin-day new=$newRuns max=$max base=$base hours=$hours rec=$rec")
  exit 0
}
Write-Output ("GO daily new=$newRuns max=$max base=$base hours=$hours rec=$rec")
