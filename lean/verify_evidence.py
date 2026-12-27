"""Verify recorded source and log digests. Run check.sh for live Lean checks."""
import hashlib, re
import json
from pathlib import Path
import sys

if not __debug__:
    sys.exit("Run Python without optimization to enable verification.")

root = Path(__file__).resolve().parent
evidence = root / "evidence"
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

for path,base in [(root / "manifest.sha256",root),
                  (evidence / "release-inputs.sha256",root.parent)]:
    for line in path.read_text().splitlines():
        digest,rel = line.split("  ",1)
        assert sha(base / rel) == digest, rel

main = json.loads((evidence / "replay-all-Solution.json").read_text())
objects = json.loads((evidence / "join-solution0925.json").read_text())
modules = {m.removeprefix("JSP1045.") for m in (evidence / "uniformization/original-build-order.txt").read_text().splitlines()}
assert set(main["proofs"]) == set(objects) == modules
assert len(modules) == 1957
records = {}
for name,key in main["proofs"].items():
    if key not in records:
        base = evidence / "tree1045" if (evidence / "tree1045" / (key+".json")).exists() else evidence
        record = json.loads((base / (key+".json")).read_text())
        logfile = base / (key+".log")
        assert sha(logfile) == record["log"], key
        log = logfile.read_text().strip()
        if "modules" in record:
            names = record["modules"]
            assert log.endswith(f"replayed {len(names)} modules"), key
            assert [line.split()[1] for line in log.splitlines() if line.startswith("input JSP1045.")] == ["JSP1045."+m for m in names]
        else:
            module = record["cmd"][-1]
            assert log == "replaying "+module and module.startswith("JSP1045."), key
            names = [module.removeprefix("JSP1045.")]
        for rel,digest in record["inputs"].items():
            if rel.startswith("Slice"):
                assert digest == sha(evidence / rel)
            else:
                assert main["hashes"][rel] == digest, rel
        records[key] = set(names)
    assert name in records[key], name
    src = "JSP1045/"+name+".lean"
    assert main["hashes"][src] == sha(root / src), src
    assert objects[name] == main["hashes"]["lib/JSP1045/"+name+".olean"], name

entry = json.loads((evidence / "logs/Submission-0946.json").read_text())
assert entry["Submission.lean"] == sha(evidence / "uniformization/OriginalSubmission.lean")
assert entry["lib/JSP1045/Solution.olean"] == objects["Solution"]
for k,v in entry.items():
    if k.startswith("logs/"):
        assert v == sha(evidence / k)
assert (evidence / "logs/Submission-replay-0946.txt").read_text().strip() == "replaying Submission"
extra = evidence / "uniformization"
details = json.loads((extra/"modules.json").read_text())
listed = (root/"build-order.txt").read_text().splitlines()
assert len(listed) == len(set(listed)) and set(details).isdisjoint(modules)
assert set(listed) == {"JSP1045."+m for m in set(details)|modules}
checked = {}
for m,d in details.items():
    src = "JSP1045/"+m+".lean"
    assert d["source"] == sha(root/src), src
    log = (extra/(m+".txt")).read_text()
    reports = re.findall(r'depends on axioms:\s*\[([^\]]+)\]',log)
    assert d["axiomReports"] == len(reports)
    assert all(set(map(str.strip,t.split(','))) == {"propext","Classical.choice","Quot.sound"} for t in reports)
    key = d["replay"]
    if key == "leanchecker":
        assert (extra/(m+"-replay.txt")).read_text().strip() == "replaying JSP1045."+m
    else:
        if key not in checked:
            rec = json.loads((extra/(key+".json")).read_text())
            log = extra/(key+".log")
            assert sha(log) == rec["log"]
            assert rec["inputs"]["Slice0820.lean"] == sha(evidence/"Slice0820.lean")
            assert log.read_text().strip().endswith(f"replayed {len(rec['modules'])} modules")
            assert [s.split()[1] for s in log.read_text().splitlines() if s.startswith('input ')] == ['JSP1045.'+s for s in rec["modules"]]
            checked[key] = rec
        rec = checked[key]
        assert m in rec["modules"] and rec["inputs"][src] == d["source"]
        assert rec["inputs"]["lib/JSP1045/"+m+".olean"] == d["olean"]
last = json.loads((extra/"entry.json").read_text())
assert last["Submission.lean"] == sha(root.parent/"Submission.lean")
assert last["UniformizationAudit.lean"] == sha(root/"UniformizationAudit.lean")
assert last["PinkCuspFinal.olean"] == details["PinkCuspFinal"]["olean"]
assert (extra/"SubmissionFull-replay.txt").read_text().strip() == "replaying Submission"
for name in ("SubmissionFull","UniformizationAudit","PinkCuspFinal"):
    reports = re.findall(r'depends on axioms:\s*\[([^\]]+)\]',(extra/(name+".txt")).read_text())
    assert len(reports)==3 and all(set(map(str.strip,t.split(','))) == {"propext","Classical.choice","Quot.sound"} for t in reports)
assert f"Scanned {len(listed)} local modules" in (extra/"JoinUniform.txt").read_text()
assert (extra/"JoinUniform.txt").read_text().strip().endswith("0 failures")
print(f"Verified recorded checksums for {len(listed)} local modules and the uniformization entry point.")
