"""Compare checked declarations against a generated, complete axiom manifest."""
from pathlib import Path
import re, sys

roots = [Path("Median.lean")] + sorted(Path("Median").glob("*.lean"))
names = []
for source in roots:
    txt = source.read_text()
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", txt):
        sys.exit(f"unsupported proof escape in {source}")
    namespace = re.search(r'^namespace ([\w.]+)',txt,re.M)[1]
    for name in re.findall(r'^(?:theorem|lemma) (\w+)', txt, re.M):
        names.append(namespace + "." + name)
audit = "import Median.Main\n" + "".join(f"#print axioms {name}\n" for name in names)
if "--generate" in sys.argv:
    Path("Audit.lean").write_text(audit)
else:
    assert Path("Audit.lean").read_text() == audit, "regenerate Audit.lean"
    seen=set()
    for line in Path(".lake/audit.txt").read_text().splitlines():
        match = re.fullmatch(r"'([\w.]+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
        assert match,line
        seen.add(match[1])
        if match[2]:
            assert set(match[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
    assert set(names)==seen and len(seen)==len(names) and seen
    print(f"Checked {len(seen)} declarations in {len(roots)} Lean source files.")
