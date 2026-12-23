"""Audit paper, claim and evidence links offline. Run from the repository root."""
import hashlib
import json
from pathlib import Path
import re
import sys
from graphlib import TopologicalSorter

E = Path("evidence")
def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def load(p):
    return json.loads(Path(p).read_text(encoding="utf-8"))

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    manuscript = Path("paper/sieve-family.tex")
    tex = manuscript.read_text(encoding="utf-8")
    bib = Path("paper/references.bib").read_text(encoding="utf-8")
    entries = dict(re.findall(r"^@\w+\{(\w+),\n(.*?)^\}", bib, flags=re.M | re.S))
    embedded = dict(re.findall(r"\\bibitem\{(\w+)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})", tex, re.S))
    cited = {key for group in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
             for key in group.split(",")}
    assert set(embedded) == set(entries) == cited
    records = load(E / "references.json")["entries"]
    for entry in records:
        key = entry["key"]
        assert entry["doi"] in entries[key] and entry["doi"] in embedded[key]
        if key == "dlmf":
            assert entry["doi"] == "10.18434/M3167" and entry["canonical_url"] in entries[key]
            for link in entry["links"]:
                if link["label"][0].isdigit():
                    assert link["url"] in embedded[key]
    assert set(d["key"] for d in records) == {"lichtman", "alaei", "dlmf", "coding"}
    assert digest("expected-output.txt") == digest(E / "verifier-output.txt")
    check = load("certxiv.json")["checks"]
    assert check == [{"run": "verify_sieve_family.py", "timeout_seconds": 90}]
    provenance = load(E / "provenance.json")
    for path, old in provenance["historical_python"]["matching_sha256"].items():
        assert old == digest(path), path
    lean = load(E / "declarations.json")
    assert lean["toolchain"] == Path("lean-toolchain").read_text().strip()
    mod = {'.'.join(p.with_suffix('').relative_to('lean').parts) for p in Path("lean").rglob("*.lean")}
    seen = re.findall(r"^replaying (\S+)$", (E/"lean-replay.txt").read_text(), re.M)
    assert set(seen) == mod
    decls = {d["name"]: d for d in lean["declarations"]}
    for name, d in decls.items():
        p = Path(d["file"])
        assert digest(p) == d["source_sha256"]
        assert name in d["output"]
        assert p.read_text(encoding="utf-8").splitlines()[d["line"]-1].split()[1] == name.split(".")[-1]
    claims = load("claim-mappings.json")["claim_mappings"]
    bykey = {c["key"]: c for c in claims}
    assert len(bykey) == len(claims) <= 64
    for c in claims:
        key = c["key"]
        assert re.fullmatch(r"[a-z0-9-]+",key)
        assert c["statement"] and c["assumptions"] and isinstance(c["dependencies"],list)
        assert set(c["dependencies"]) <= bykey.keys()
        for attr in ("references","background"):
            assert set(c.get(attr,[])) <= cited
        q = c["quote"]
        assert tex.count(q) == 1 and 0 < len(q.encode("utf-8")) <= 1024, key
        for line in q.splitlines():
            assert not re.search(r"(?<!\\)%", line), key
    order = list(TopologicalSorter({k:c["dependencies"] for k,c in bykey.items()}).static_order())
    direct = {c["declaration"] for c in claims if "declaration" in c}
    assert {"Sieve.Prune.Decode.correct","SieveRank.sharp","Sieve.Prune.hall_rows",
            "Sieve.Prune.block_slack","Sieve.Prune.low_certificate","Sieve.Prune.high_certificate"} <= direct
    assert all(name in decls and "axioms" in decls[name] and not name.startswith("GraphAlgebra.") for name in direct)
    assert {"SieveRank.Family.threshold", "SieveRank.Family.contraction", "SieveRank.Family.no_finite_endpoint",
            "SieveRank.Prefix.sharp_bands", "SieveRank.Prefix.relative_boundary", "SieveRank.Prefix.relative_sharp",
            "Sieve.Prune.Batch.nearest", "Sieve.Prune.Batch.deviation", "Sieve.Prune.Batch.miss_pair",
            "Sieve.Prune.Batch.risk"} <= direct
    assert {q for q in re.findall(r"^#check (\S+)$", (E/"Declarations.lean").read_text(), re.M)} == {
        name for name, d in decls.items() if "axioms" in d}
    assert all(set(d.get("axioms", [])) <= {"propext", "Classical.choice", "Quot.sound"} for d in decls.values())
    assert len(mod) == provenance["v4"]["modules"]
    assert len(direct) == provenance["v4"]["directly_linked_theorems"]
    assert len(claims) == provenance["v4"]["claims"]
    assert sum("axioms" in d for d in decls.values()) == provenance["v4"]["selected_lean_theorems"]
    assert sum("axioms" not in d for d in decls.values()) == provenance["v4"]["context_definitions"]
    pages = {"hub-law":28, "agreement":2, "limiting-law":2, "weights":3, "prefix-decoder":28,
             "boundary":3, "prefix-obstruction":4, "reconstruction":1, "ambiguity":7, "rank-drop":5,
             "sharp-exact":28, "errors":5, "finite-transfer":28, "mean-drop":8, "gap":9,
             "variance-gap":9, "count-estimator":10, "labelled-bound":10, "samples":6,
             "empirical-rank":11, "fourth-inputs":30, "squared-norm":30, "taylor":30, "fourth-order":12,
             "finite-sampling":6, "power-sums":14, "scaling":17, "frame-cost":30, "cost":18,
             "load-comparison":30, "density-fallback":19, "majorization":19, "hall-rows":30,
             "block-slack":30, "block-matching":20, "capacity":20, "low-event":30, "high-event":30,
             "numerical-tv":23, "finite-optimum":21, "limit-optimum":22, "quota-floor":30,
             "root-enclosure":23, "common-optimizer":23}
    pages.update({'shared-report': 29, 'separate-bands': 29, 'family-threshold': 29, 'no-endpoint': 29, 'scaled-drop': 29, 'strict-bands': 29, 'band-contact': 29, 'two-misses': 29, 'nearest-mean': 29, 'one-deviation': 29, 'weighted-risk': 29})
    assert set(pages) == bykey.keys()
    # The line ranges are corroborating output of the unchanged Python verifier.
    # For illustration-only checks these do not certify the universal claim.
    output = Path("expected-output.txt").read_text().splitlines()
    checks = {"numerical-tv": [23,35], "fourth-inputs":[1,1], "squared-norm":[11,11],
              "taylor":[2,2], "root-enclosure":[len(output)-3,len(output)-2]}
    # These are supporting computations, not additional premises of the paper's theorems.
    related = {
        "boundary":["Sieve.Prune.Decode.first_two", "Sieve.Prune.Decode.first_failure"],
        "weights":["Sieve.Prune.cofactor","Sieve.Prune.outgoing"],
        "reconstruction":["Sieve.Prune.Decode.identifiable_scaled","Sieve.Prune.Decode.realizable"],
        "rank-drop":["SieveRank.compareStages","SieveRank.ratio_eq_iff"],
        "errors":["Sieve.Prune.Margin.relative_bands","Sieve.Prune.Margin.exact_margin"],
        "mean-drop":["Sieve.Prune.Occupancy.strict_transfer","Sieve.Prune.Occupancy.normalized"],
        "fourth-order":["Sieve.Prune.unpruned_degree","Sieve.FiniteInputs.pairCount_eq"],
        "power-sums":["Sieve.Prune.moment_chain","Sieve.Prune.Walk.stage_law"],
        "cost":["Sieve.Prune.lower_frame","Sieve.Prune.framed_realized","Sieve.Prune.costs"],
        "majorization":["Sieve.Prune.power_sum","Sieve.Prune.assigned_le_covered"],
        "capacity":["Sieve.Prune.assigned_le_covered"],
        "finite-optimum":["Sieve.Prune.cap_moment"],
        "limit-optimum":["Sieve.Prune.cap_moment"],
        "common-optimizer":["Sieve.Schedule.count_moves","Sieve.Schedule.valid_target"]}
    related["rank-drop"].append("SieveRank.Family.contraction")
    related["errors"].extend(["SieveRank.Prefix.relative_sharp", "SieveRank.Prefix.relative_boundary"])
    related["variance-gap"] = ["Sieve.Prune.Batch.miss_pair"]
    related["count-estimator"] = ["Sieve.Prune.Batch.nearest", "Sieve.Prune.Batch.deviation", "Sieve.Prune.Batch.risk"]
    related["samples"] = ["Sieve.Prune.Batch.risk", "Sieve.Prune.Occupancy.strict_transfer"]
    result = []
    for key in order:
        c = bykey[key]
        q = c["quote"]
        x = dict(key=key, pdf_page=pages[key], tex_line=tex.count("\n",0,tex.index(q))+1,
                 dependencies=c["dependencies"], assumptions=c["assumptions"])
        if "declaration" in c:
            d = decls[c["declaration"]]
            assert d["name"] in q.replace(r"\_", "_")
            x.update(scope="Lean declaration under stated hypotheses", declaration=d["name"],
                     source=d["file"],source_line=d["line"],signature=d["output"])
        elif key in ("numerical-tv","root-enclosure"):
            x.update(scope="numerical enclosure with written justification")
        else:
            x.update(scope="written proof")
        if key in checks:
            x.update(verifier_output_lines_inclusive=checks[key])
        if key in related:
            assert all(v in decls for v in related[key])
            x.update(related_finite_results_only=related[key])
        result.append(x)
    data = {"manuscript_sha256":digest(manuscript),"claim_mappings_sha256":digest("claim-mappings.json"),
            "scope_note":"The v3 journal replay covers Python. The v4 kernel replay covers the named Lean statements under their explicit hypotheses. Related lemmas do not certify the full analytical result. Each passage remains subject to its own hypotheses and proof.",
            "claims":result}
    rendered = json.dumps(data,ensure_ascii=False,indent=2)+"\n"
    if sys.argv[1:] == ["--write"]:
        (E/"index.json").write_text(rendered,encoding="utf-8")
    else:
        assert not sys.argv[1:], "Use --write only when regenerating the index."
        assert (E/"index.json").read_text(encoding="utf-8") == rendered
    print(f"{len(claims)} unique manuscript passages, dependency graph acyclic, {len(direct)} linked Lean theorems.")
    print(f"{len(mod)} replayed Lean modules, {len(cited)} bibliography keys, {len(records)} detailed source records.")
    print("Index consistent. Mathematical validity and journal status are separate checks.")

if __name__ == "__main__":
    main()
