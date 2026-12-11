# currency_check.ps1
# Keeps the hand-maintained pages from silently drifting.
# For every page in docs/ that carries a "page state: run N" stamp, compare N
# with the ledger's highest run number M. If N < M, insert (or refresh) a
# visible machine-owned badge right under <main>, saying the content is as of N
# while the record is at M. If the page is current, remove any old badge.
# It never touches the page's content - only the marked badge block.
# Usage: powershell -File currency_check.ps1 [-DryRun]

param([switch]$DryRun)

$repo = 'C:\Users\Admin\Desktop\decode\PvNP-Lean'
$docs = Join-Path $repo 'docs'
$ledger = Join-Path $repo 'record\TETHER_VPVNP_TRANSFER_RECORD.md'
$marker = '<!-- pvnp-currency -->'

if (-not (Test-Path $ledger)) { Write-Output 'no ledger'; exit 1 }
$max = 0
foreach ($l in [System.IO.File]::ReadLines($ledger)) {
  if ($l -cmatch '^RUN (\d+)') { $v = [int]$Matches[1]; if ($v -gt $max) { $max = $v } }
}
$today = Get-Date -Format 'yyyy-MM-dd'
Write-Output ("ledger max run: $max")

$enc = New-Object System.Text.UTF8Encoding($false)
$changed = 0
Get-ChildItem $docs -Filter '*.html' | ForEach-Object {
  $p = $_.FullName
  $t = [IO.File]::ReadAllText($p, [Text.Encoding]::UTF8)
  $sm = [regex]::Match($t, 'page state: run (\d+)')
  if (-not $sm.Success) { return }
  $n = [int]$sm.Groups[1].Value
  $hasBadge = $t.Contains($marker)
  if ($n -lt $max) {
    $badge = $marker + "`n" + '<div class="pvnp-currency" style="margin:10px 0 4px;padding:8px 12px;border-left:4px solid #eab308;background:#fef9c3;color:#1f2937;font-size:0.82rem;">page content as of run ' + $n + '; the record is at run ' + $max + ' (' + $today + '). The generated pages (status, record) are current; this hand-maintained page is not. <a href="status.html">status.html</a></div>'
    if ($hasBadge) {
      $t2 = [regex]::Replace($t, '(?s)' + [regex]::Escape($marker) + '.*?</div>', $badge)
    } else {
      $main = [regex]::Match($t, '<main[^>]*>')
      if (-not $main.Success) { return }
      $t2 = $t.Insert($main.Index + $main.Length, "`n" + $badge)
    }
    if ($t2 -ne $t) {
      if (-not $DryRun) { [IO.File]::WriteAllText($p, $t2, $enc) }
      Write-Output ("stale: " + $_.Name + " (page run $n, record $max)")
      $script:changed++
    }
  } elseif ($hasBadge) {
    $t2 = [regex]::Replace($t, '(?s)\s*' + [regex]::Escape($marker) + '.*?</div>', '')
    if (-not $DryRun) { [IO.File]::WriteAllText($p, $t2, $enc) }
    Write-Output ("current, badge removed: " + $_.Name)
    $script:changed++
  }
}
Write-Output ("pages changed: $changed" + $(if ($DryRun) { ' (dry run, nothing written)' } else { '' }))
