# zenodo_mint.ps1
# Mints the next version of the formalization paper on Zenodo, fully via API,
# using the token in the user's env file (line with the 60-char token).
# Usage:
#   powershell -NoProfile -ExecutionPolicy Bypass -File zenodo_mint.ps1 `
#     -Pdf "C:\path\paper.pdf" -Version "v4" -Description "..." [-Title "..."] [-DryRun]
# It reads the record to version from record/scripts/zenodo_latest.txt.
# On success it writes the new record id to that file and prints DOI + checksum.

param(
  [Parameter(Mandatory=$true)][string]$Pdf,
  [Parameter(Mandatory=$true)][string]$Version,
  [Parameter(Mandatory=$true)][string]$Description,
  [string]$Title = 'A Machine-Verified Antichecker Ladder: Explicit Kernel-Certified Certificates and Measured Laws for a Toy SAT-versus-DNF Separation',
  [switch]$DryRun,
  [switch]$NoPublish
)

$ErrorActionPreference = 'Stop'
$repo = 'C:\Users\Admin\Desktop\decode\PvNP-Lean'
$latestFile = Join-Path $repo 'record\scripts\zenodo_latest.txt'
$log = Join-Path $repo 'record\scripts\zenodo_mint.log'
function Log([string]$m) { Add-Content -Path $log -Value ('[' + (Get-Date -Format 'yyyy-MM-dd HH:mm:ss') + '] ' + $m) }

# token: the 60-char line in the env file (the GitHub PAT is ghp_ prefixed and shorter)
$zen = $null
foreach ($l in (Get-Content 'C:\Users\Admin\Desktop\.env.git-ignore-access')) {
  $t = $l.Trim()
  if ($t.Length -eq 60 -and $t -notmatch '^ghp_') { $zen = $t; break }
}
if (-not $zen) { Log 'no zenodo token found'; throw 'no zenodo token found' }
$auth = @{ Authorization = "Bearer $zen" }

if (-not (Test-Path $Pdf)) { Log ('pdf missing: ' + $Pdf); throw 'pdf missing' }
$name = Split-Path $Pdf -Leaf
$sha = (Get-FileHash $Pdf -Algorithm MD5).Hash.ToLower()

$from = (Get-Content $latestFile -TotalCount 1).Trim()
if (-not $from) { Log 'no latest record id'; throw 'no latest record id' }
Log ('minting from record ' + $from + ' with ' + $name + ' md5=' + $sha)

# 1. new version
$nv = Invoke-RestMethod -Uri ("https://zenodo.org/api/deposit/depositions/$from/actions/newversion") -Headers $auth -Method Post -Body '{}' -TimeoutSec 120
$draftUrl = $nv.links.latest_draft
if (-not $draftUrl) { Log 'newversion returned no latest_draft'; throw 'newversion failed' }
$draftId = ($draftUrl -split '/')[-1]
Log ('draft id ' + $draftId)

if ($DryRun) {
  Log ('DRYRUN: would upload to ' + $draftId + ' and publish; deleting the dry-run draft')
  try { Invoke-RestMethod -Uri ("https://zenodo.org/api/deposit/depositions/$draftId") -Headers $auth -Method Delete -TimeoutSec 60 | Out-Null } catch {}
  Write-Output ("dry-run ok; draft " + $draftId + " removed")
  exit 0
}

# 2. clear inherited files
$d = Invoke-RestMethod -Uri ("https://zenodo.org/api/deposit/depositions/$draftId") -Headers $auth -Method Get -TimeoutSec 60
foreach ($f in $d.files) {
  try { Invoke-RestMethod -Uri $f.links.self -Headers $auth -Method Delete -TimeoutSec 60 | Out-Null } catch { Log ('file delete failed: ' + $f.id) }
}

# 3. upload the new file (curl.exe -F; verified against a throwaway deposition)
$curl = 'C:\Windows\System32\curl.exe'
if (-not (Test-Path $curl)) { $curl = 'curl.exe' }
$upUrl = "https://zenodo.org/api/deposit/depositions/$draftId/files"
$out = & $curl -s -w "`nHTTP:%{http_code}" -H "Authorization: Bearer $zen" -F ("file=@" + $Pdf + ";type=application/pdf") $upUrl 2>&1
$code = ($out | Select-Object -Last 1)
$payload = ($out | Select-Object -First 1)
if ($code -notmatch 'HTTP:20[01]') {
  Log ('upload failed: ' + $code + ' ' + $payload)
  throw 'upload failed'
}
Log 'uploaded'

# 4. metadata (the full legacy schema, with ORCID and keywords)
# CONCEPT-DOI NOTE: the PDF should cite the CONCEPT DOI (10.5281/zenodo.25021289), never a
# version record, so the link in the paper always resolves to the newest deposit.
# The publication_date uses the machine date on purpose (Run 1100-COR's rule).
$body = @{
  metadata = @{
    title = $Title
    upload_type = 'publication'
    publication_type = 'preprint'
    description = $Description
    creators = @(@{ name = 'Nwukor, Isaiah'; orcid = '0009-0003-6738-0730' })
    keywords = @('proof complexity','machine-checked certificates','P vs NP','formal verification','Lean (proof assistant)','antichecker')
    license = 'cc-by-4.0'
    version = $Version
    language = 'eng'
    publication_date = (Get-Date -Format 'yyyy-MM-dd')
    access_right = 'open'
  }
} | ConvertTo-Json -Depth 6
$put = Invoke-RestMethod -Uri ("https://zenodo.org/api/deposit/depositions/$draftId") -Headers ($auth + @{'Content-Type'='application/json'}) -Method Put -Body $body -TimeoutSec 120
Log ('metadata set: version=' + $put.metadata.version)

# 5. verify the draft file checksum before publishing
$chk = Invoke-RestMethod -Uri ("https://zenodo.org/api/deposit/depositions/$draftId") -Headers $auth -Method Get -TimeoutSec 60
$draftMd5 = ($chk.files[0].checksum -replace '^md5:','')
if ($draftMd5 -ne $sha) {
  Log ('CHECKSUM MISMATCH draft=' + $draftMd5 + ' local=' + $sha + '; not publishing')
  throw 'checksum mismatch'
}

if ($NoPublish) {
  Log ('NOPUBLISH: upload+metadata+checksum verified (' + $draftMd5 + '); deleting the draft')
  try { Invoke-RestMethod -Uri ("https://zenodo.org/api/deposit/depositions/$draftId") -Headers $auth -Method Delete -TimeoutSec 60 | Out-Null } catch {}
  Write-Output ("no-publish ok; verified " + $draftMd5 + "; draft " + $draftId + " removed")
  exit 0
}

# 6. publish
$pub = Invoke-RestMethod -Uri ("https://zenodo.org/api/deposit/depositions/$draftId/actions/publish") -Headers $auth -Method Post -Body '{}' -TimeoutSec 180
$doi = $pub.doi
$recId = $pub.record_id
if (-not $recId) { $recId = $draftId }
Set-Content -Path $latestFile -Value $recId
Set-Content -Path (Join-Path $repo 'record\scripts\paper_last_mint.txt') -Value (Get-Date -Format 'yyyy-MM-ddTHH:mm:ss') -NoNewline
try {
  $mx = 0
  foreach ($l in [System.IO.File]::ReadLines((Join-Path $repo 'record\TETHER_VPVNP_TRANSFER_RECORD.md'))) { if ($l -cmatch '^RUN (\d+) ') { $v = [int]$Matches[1]; if ($v -gt $mx) { $mx = $v } } }
  Set-Content -Path (Join-Path $repo 'record\scripts\paper_baseline.txt') -Value $mx -NoNewline
} catch { Log 'baseline update failed' }
Log ('published: doi=' + $doi + ' rec=' + $recId + ' md5=' + $sha)
Write-Output ("published doi=" + $doi + " record=" + $recId + " md5=" + $sha)
