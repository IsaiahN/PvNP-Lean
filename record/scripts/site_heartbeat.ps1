# site_heartbeat.ps1
# The six-hour GitHub Pages heartbeat.
# Pulls the repo, regenerates the generated pages from the ledger, and pushes
# only when the rendered output actually changed. It never edits hand-maintained
# prose pages and never touches the ledger. ASCII only, so PowerShell parses it
# the same under any codepage.

$ErrorActionPreference = 'Continue'
$repo = 'C:\Users\Admin\Desktop\decode\PvNP-Lean'
$log  = Join-Path $repo 'record\scripts\heartbeat.log'

function Log([string]$m) {
  $line = '[' + (Get-Date -Format 'yyyy-MM-dd HH:mm:ss') + '] ' + $m
  Add-Content -Path $log -Value $line
}

if (-not (Test-Path $repo)) { Log 'repo missing, abort'; exit 1 }
Set-Location $repo

try {
  git pull --rebase --autostash origin main 2>&1 | Out-Null
  Log 'pull ok'
} catch {
  Log ('pull failed: ' + $_.Exception.Message)
}

# regenerate the generated pages (they read the ledger)
$gens = @('gen_fulllog.py', 'gen_status.py', 'gen_pages.py')
foreach ($g in $gens) {
  $p = Join-Path $repo ('record\scripts\' + $g)
  if (Test-Path $p) {
    try {
      $out = python $p 2>&1
      Log ($g + ' -> ' + (($out | Select-Object -Last 1) -join ' '))
    } catch {
      Log ($g + ' FAILED: ' + $_.Exception.Message)
    }
  } else {
    Log ($g + ' missing')
  }
}

# commit only if the rendered docs changed
$changed = git status --porcelain -- docs
if ([string]::IsNullOrWhiteSpace($changed)) {
  Log 'no rendered change'
  exit 0
}

git add docs
$stamp = Get-Date -Format 'yyyy-MM-dd HH:mm'
$msg = 'Site heartbeat ' + $stamp + ': generated pages regenerated from the ledger (gen_fulllog/gen_status/gen_pages). Generated output only; hand-maintained pages and the ledger untouched. No P=NP or P!=NP claim.'
try {
  git commit -m $msg 2>&1 | Out-Null
  Log 'committed'
} catch {
  Log ('commit failed: ' + $_.Exception.Message)
}

$pushed = $false
# the token lives outside the repo, in the user's env file; never committed.
# Token-first since 2026-12-13: the credential store's push failed silently
# (no output, branch left ahead), while the token push landed.
$tokFile = 'C:\Users\Admin\Desktop\.env.git-ignore-access'
$tok = $null
if ($env:GITHUB_TOKEN) { $tok = $env:GITHUB_TOKEN }
elseif (Test-Path $tokFile) { $tok = (Get-Content $tokFile -TotalCount 1).Trim() }
if ($tok) {
  git push ('https://' + $tok + '@github.com/IsaiahN/PvNP-Lean.git') main 2>&1 | Out-Null
  $pushed = ($LASTEXITCODE -eq 0)
}
if (-not $pushed) {
  git push origin main 2>&1 | Out-Null
  $pushed = ($LASTEXITCODE -eq 0)
}
if ($pushed) { Log 'pushed' } else { Log 'push failed (will retry next beat)' }
exit 0
