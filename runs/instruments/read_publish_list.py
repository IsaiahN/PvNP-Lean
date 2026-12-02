import re
import sys

sys.stdout.reconfigure(encoding="utf-8")
s = open("publish_repo.py", encoding="utf-8").read()
m = re.search(r"REPO\s*=\s*[\"\'](.+?)[\"\']", s)
print("REPO =", m.group(1) if m else "not found")
files = re.findall(r"[\"\']([\w\-./]+?\.(?:py|md|json|jsonl|lean|toml))[\"\']", s)
print("staged file count:", len(files))
for f in files:
    print(" ", f)
