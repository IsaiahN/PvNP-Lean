# paper_guard.ps1
# Prints one GO/HOLD line for the paper heartbeat. No writes.
# The paper cadence is 48 hours: GO when the last mint is at least 48 hours old
# and at least one new run-line has landed since (so a version always carries
# new content). No volume threshold - the site carries the hourly churn.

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

if ($hours -lt 48) {
  Write-Output ("HOLD cooldown new=$newRuns count=$count base=$base hours=$hours rec=$rec")
  exit 0
}
if ($newRuns -lt 1) {
  Write-Output ("HOLD nothing-new new=$newRuns count=$count base=$base hours=$hours rec=$rec")
  exit 0
}
Write-Output ("GO cadence new=$newRuns count=$count base=$base hours=$hours rec=$rec")
