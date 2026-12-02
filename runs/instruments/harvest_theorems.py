"""
Bulk theorem harvester for the P vs NP literature graph.

DISCOVERY INPUT ONLY. A harvested title/abstract is NOT a node and NOT a
boundary. Per METHOD/12: describe before you place, name and source before you
plot. Every output here is provisional until a source is opened.

Sources: arXiv API (Atom), Zenodo API (JSON). Polite delays included.
"""
import json, re, sys, time, urllib.parse, urllib.request
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from pathlib import Path

OUT = Path(__file__).parent
ARXIV = "http://export.arxiv.org/api/query?"
ZENODO = "https://zenodo.org/api/records?"
UA = {"User-Agent": "literature-graph-harvester/1.0 (mailto:research@example.com)"}
NS = {"a": "http://www.w3.org/2005/Atom"}

ARXIV_QUERIES = [
    'cat:cs.CC AND all:"circuit lower bounds"',
    'cat:cs.CC AND all:"natural proofs"',
    'cat:cs.CC AND all:"algebrization"',
    'cat:cs.CC AND all:"relativization"',
    'cat:cs.CC AND all:"proof complexity"',
    'cat:cs.CC AND all:"Extended Frege"',
    'cat:cs.CC AND all:"Frege lower bounds"',
    'cat:cs.CC AND all:"antichecker"',
    'cat:cs.CC AND all:"hardness magnification"',
    'cat:cs.CC AND all:"average-case complexity"',
    'cat:cs.CC AND all:"meta-complexity"',
    'cat:cs.CC AND all:"range avoidance"',
    'cat:cs.CC AND all:"learning from failures"',
    'cat:cs.CC AND all:"NEXP lower bounds"',
    'cat:cs.CC AND all:"derandomization"',
    'cat:cs.CC AND all:"pseudorandom generators"',
    'cat:cs.CC AND all:"one-way functions" AND all:"NP"',
    'cat:cs.CC AND all:"P vs NP"',
    'cat:cs.CC AND all:"lower bounds for SAT"',
    'cat:cs.CC AND all:"time-space tradeoffs"',
    'cat:cs.CC AND all:"barriers" AND all:"circuit"',
    'cat:cs.CC AND all:"constructive separations"',
    'cat:cs.CC AND all:"Pessiland"',
    'cat:cs.CC AND all:"witness encryption"',
    'cat:cs.CC AND all:"fine-grained lower bounds"',
    'cat:cs.CC AND all:"random restrictions"',
    'cat:cs.CC AND all:"monotone circuits"',
    'cat:cs.CC AND all:"AC0 lower bounds"',
    'cat:cs.CC AND all:"arithmetic circuits"',
    'cat:cs.CC AND all:"polynomial identity testing" AND all:"lower bounds"',
]
ZENODO_QUERIES = [
    "proof complexity", "circuit lower bounds", "P versus NP",
    "computational complexity barriers", "average-case complexity",
    "natural proofs", "algebrization", "meta-complexity",
    "hardness magnification", "constructive separations",
]

# Transparent, auditable keyword classes. Multi-label. This is a MEASUREMENT:
# it says what text mentions, never what a theorem settles.
CLASSES = {
    "BARRIER": ["natural proof", "algebrization", "relativization", "barrier", "impossibility", "non-relativizing", "non-algebrizing"],
    "CIRCUIT_LOWER_BOUND": ["lower bound", "lower bounds", "size hierarchy", "depth hierarchy", "ac0", "monotone circuit", "formula size", "circuit complexity", "circuit size"],
    "PROOF_COMPLEXITY": ["frege", "proof system", "resolution", "cutting planes", "tautolog", "proof complexity", "proof size", "ips"],
    "ANTICHECKER_META": ["antichecker", "anti-checker", "meta-complexity", "mcsp", "minimum circuit size", "hardness magnification", "learning from", "adversar"],
    "AVERAGE_CASE_SAMPLING": ["average-case", "average case", "distnp", "samplable", "impagliazzo", "levin", "pessiland", "one-way function", "pseudorandom", "universal sampler"],
    "CONDITIONAL_IMPLICATION": ["conditional", "assuming", "implies", "equivalent", "if and only if", "characterization"],
    "CONSTRUCTIVE_REFUTER": ["constructive separation", "refuter", "explicit construction", "derandomization", "constructive"],
    "CRYPTO": ["witness encryption", "obfuscation", "one-way function", "cryptograph", "i.o.", "indistinguishab"],
    "FINE_GRAINED": ["fine-grained", "seth", "eth", "3sum", "strong exponential time"],
    "ARITHMETIC_VPVNP": ["arithmetic circuit", "vp", "vnp", "permanent", "determinant", "geometric complexity", "gct"],
}


def fetch(url, attempts=3):
    for i in range(attempts):
        try:
            req = urllib.request.Request(url, headers=UA)
            return urllib.request.urlopen(req, timeout=40).read()
        except Exception as exc:
            if i == attempts - 1:
                raise
            print("  retry", i + 1, type(exc).__name__)
            time.sleep(5 * (i + 1))


def fetch_arxiv(query, maximum=100):
    url = ARXIV + urllib.parse.urlencode({
        "search_query": query, "start": 0, "max_results": maximum,
        "sortBy": "relevance", "sortOrder": "descending"})
    root = ET.fromstring(fetch(url))
    out = []
    for e in root.findall("a:entry", NS):
        aid = (e.findtext("a:id", "", NS) or "").strip()
        title = " ".join((e.findtext("a:title", "", NS) or "").split())
        summ = " ".join((e.findtext("a:summary", "", NS) or "").split())
        authors = [a.findtext("a:name", "", NS) for a in e.findall("a:author", NS)]
        pub = (e.findtext("a:published", "", NS) or "")[:10]
        out.append({
            "source": "arxiv", "id": aid, "title": title, "abstract": summ,
            "authors": authors, "year": pub[:4], "date": pub,
            "url": aid.replace("http://", "https://"),
        })
    return out


def fetch_zenodo(query, size=100):
    url = ZENODO + urllib.parse.urlencode({"q": query, "size": size, "sort": "mostrecent"})
    data = json.loads(fetch(url))
    out = []
    for h in data.get("hits", {}).get("hits", []):
        md = h.get("metadata", {}) or {}
        title = " ".join((md.get("title") or "").split())
        desc = " ".join(re.sub("<[^>]+>", " ", md.get("description") or "").split())
        creators = [c.get("name", "") for c in md.get("creators", []) or []]
        pub = (md.get("publication_date") or "")[:10]
        out.append({
            "source": "zenodo", "id": str(h.get("id")), "title": title,
            "abstract": desc[:2000], "authors": creators, "year": pub[:4],
            "date": pub, "url": h.get("links", {}).get("self_html", ""),
        })
    return out


def classify(rec):
    text = (rec.get("title", "") + " " + rec.get("abstract", "")).lower()
    return [name for name, kws in CLASSES.items() if any(k in text for k in kws)]


def main(skip_arxiv=False):
    if skip_arxiv:
        with open(OUT / "theorem_corpus.json", encoding="utf-8") as f:
            records = json.load(f)
        print("Loaded", len(records), "existing arXiv records")
    else:
        records = []
        for q in ARXIV_QUERIES:
            print("arXiv:", q[:64])
            try:
                got = fetch_arxiv(q)
                for r in got:
                    r["query"] = q
                records.extend(got)
                print("  ", len(got))
            except Exception as exc:
                print("  FAILED", type(exc).__name__, str(exc)[:80])
            time.sleep(3.2)
    for q in ZENODO_QUERIES:
        print("Zenodo:", q)
        try:
            got = fetch_zenodo(q)
            for r in got:
                r["query"] = q
            records.extend(got)
            print("  ", len(got))
        except Exception as exc:
            print("  FAILED", type(exc).__name__, str(exc)[:80])
        time.sleep(1.5)

    # dedupe: arXiv id / Zenodo id, case-insensitive title fallback
    seen, unique = set(), []
    for r in records:
        key = r["source"] + ":" + r["id"].lower().rstrip("/")
        alt = "title:" + re.sub(r"\W+", "", r["title"].lower())[:120]
        if key in seen or alt in seen:
            continue
        seen.add(key); seen.add(alt)
        r["classes"] = classify(r)
        unique.append(r)

    with open(OUT / "theorem_corpus.json", "w", encoding="utf-8") as f:
        json.dump(unique, f, ensure_ascii=False, indent=1)

    counts = Counter()
    for r in unique:
        for c in r["classes"]:
            counts[c] += 1
    by_year = Counter(r["year"] for r in unique if r["year"])

    lines = [
        "# Theorem-class census (BULK HARVEST — PROVISIONAL)",
        "",
        "**This is a measurement, not an explanation.** It answers *what text mentions a class*,",
        "never *what a theorem settles*. No record below is a node and no record draws a boundary",
        "until its source is opened and the METHOD/12 worksheet is filled.",
        "",
        f"- Raw records fetched: {len(records)}",
        f"- Unique after dedupe: {len(unique)}",
        f"- arXiv queries: {len(ARXIV_QUERIES)} · Zenodo queries: {len(ZENODO_QUERIES)}",
        f"- Years covered (top 12): {by_year.most_common(12)}",
        "",
        "## Classes (multi-label; a paper may appear in several)",
        "",
        "| class | papers | what you would observe if this class paid | boundary status |",
        "|---|---:|---|---|",
    ]
    EFFECT = {
        "BARRIER": "a proof attempt fails for a stated structural reason, regardless of cleverness",
        "CIRCUIT_LOWER_BOUND": "an explicit function is shown to need a circuit size above a bound",
        "PROOF_COMPLEXITY": "a family of tautologies needs proofs above a size bound in a named system",
        "ANTICHECKER_META": "an explicit NO-instance / adversary is constructed for a solver",
        "AVERAGE_CASE_SAMPLING": "a hard distribution is sampled or a sampler dominates an ensemble",
        "CONDITIONAL_IMPLICATION": "one statement yields another under a stated premise",
        "CONSTRUCTIVE_REFUTER": "an explicit witness certifies a separation instead of a nonconstructive one",
        "CRYPTO": "a cryptographic primitive yields a complexity separation",
        "FINE_GRAINED": "a fine-grained assumption yields a lower bound for a specific problem",
        "ARITHMETIC_VPVNP": "an algebraic lower bound transfers or fails to transfer to Boolean",
    }
    for name, n in counts.most_common():
        lines.append(f"| {name} | {n} | {EFFECT[name]} | PROVISIONAL — no boundary until opened |")
    lines += [
        "",
        "## What this does not measure",
        "",
        "- It does not measure whether a theorem is true, named correctly, or relevant.",
        "- Keyword classes are multi-label and overlap; counts are not independent witnesses (Fig 2 :31).",
        "- A class with many papers is not a class with a viable route (Fig 8 :39).",
        "- arXiv and Zenodo are two closures; OpenAlex and Semantic Scholar were rate-limited or budgeted.",
        "",
        "## Next cut",
        "",
        "Sort each class by relevance, open the top candidates, and fill the worksheet:",
        "EFFECT / NAME+SOURCE / STATEMENT / EXCLUDES / LEAVES OPEN / BONDS / FIGURE LINE / REVERSED BY.",
        "Only then may a node be plotted or a boundary drawn.",
    ]
    with open(OUT / "THEOREM_CLASS_CENSUS.md", "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print("\nUnique:", len(unique))
    for name, n in counts.most_common():
        print(f"  {name}: {n}")


if __name__ == "__main__":
    main(skip_arxiv="--zenodo-only" in sys.argv)
