"""Check the local theorem inventory and axiom dependencies of the external compiler."""
from pathlib import Path
import re
import sys

roots = [Path("Median.lean")] + sorted(Path("Median").glob("*.lean"))
imports = "".join(f"import {'.'.join(p.with_suffix('').parts)}\n" for p in roots)
names = []
for source in roots:
    txt = source.read_text()
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", txt):
        sys.exit(f"unsupported proof escape in {source}")
    namespaces = re.findall(r'^namespace ([\w.]+)',txt,re.M)
    if len(set(namespaces)) != 1:
        sys.exit(f"update namespace handling for {source}")
    for line in txt.splitlines():
        if re.search(r'\b(?:theorem|lemma)\s',line) and not line.lstrip().startswith("--"):
            match = re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) ([\w']+)(?:\s|$)", line)
            if not match:
                sys.exit(f"unaudited declaration in {source}: {line}")
            names.append(namespaces[0] + "." + match[1])
external = ['Pnp3.Complexity.Uniform.V1.Circuit.' + name for name in
            ('runCircuit_accept_iff', 'runCircuit_eval_of_decidesAt', 'runCircuit_size_le_poly')]
audit = imports + "".join(
    f"#print axioms {name}\n" for name in names + external)
if "--generate" in sys.argv:
    Path("Audit.lean").write_text(audit)
    print(f"Wrote {len(names)} local and {len(external)} external checks.")
else:
    if Path("Audit.lean").read_text() != audit:
        sys.exit("regenerate Audit.lean")
    seen = set()
    # Lean may wrap a long axiom list after a comma.
    report = re.sub(r",\n[ \t]+", ", ", Path(".lake/audit.txt").read_text())
    for line in report.splitlines():
        match = re.fullmatch(r"'([\w.']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
        if not match or match[1] in seen:
            sys.exit(f"unexpected or duplicate entry: {line}")
        seen.add(match[1])
        if match[2] and not set(match[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}:
            sys.exit(f"unexpected dependency: {line}")
    if not names or set(names + external) != seen or len(names + external) != len(seen):
        sys.exit("incomplete axiom inventory")
    print(f"Checked {len(names)} declarations in {len(roots)} local Lean files and {len(external)} imported compiler theorems.")
