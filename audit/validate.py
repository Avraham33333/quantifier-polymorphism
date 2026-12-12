"""Fail closed when checking the published standard and supplementary evidence."""
import csv
import re
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")
out = Path(sys.argv[1] if len(sys.argv) > 1 else "results")
subprocess.run([sys.executable, "audit/check.py", str(out)], check=True)
def log(file, *phrases):
    text = (out / file).read_text()
    assert not re.search(r"warning:|error:|sorryAx|declaration uses .sorry.", text, re.I), file
    for phrase in phrases:
        assert phrase in text, (file, phrase)
    return text

log("Version.txt", "version 4.36.0,")
log("Build.log", "Build completed successfully")
log("CleanBuild.log", "Build completed successfully")
log("Fresh.log", "replaying Paper with --fresh", "Exit 0")
for checker in ("Official", "Second"):
    assert len(re.findall(r"^PASS ", log("Serial" + checker + ".log"), re.M)) == 66
log("Closure.log", "Checked all 740 roots", "Constructors and recursors match.")
log("EndToEnd.log", "ClassicalTM.Machine", "ClassicalTM.NP", "ClassicalTM.theorem11",
    "ClassicalTM.splitting_complete", "ClassicalTM.representations",
    "ClassicalTM.lengths_equivalent", "ClassicalTM.outcomes", "ClassicalTM.promised_both")
log("Revision.log")
log("WordTime.log", "QP.RAM.packed", "QP.RAM.proposition10", "QP.RAM.instruction_bound", "QP.RAM.width")
log("RunPrefix.log", "73720 word machine executions passed")
log("RunBinary.log", "Checked 2047 bit strings")
log("Prefix.txt", "All 73707 cases agree")
log("Hardware.log", "Passed 3969 two-input runs")
dep = log("Dependencies.txt", "Cycles with theorems []", "Named theorems in cycle set()",
    "No external complexity result in its proof.", "Checked 21141 reachable names from 740 results.")
for name in ["QP.RAM.tick", "QP.RAM.emit_ok", "QP.RAM.upward", "QP.RAM.downward",
             "QP.RAM.width", "QP.Cost.solve_cost", "QP.Cost.returned"]:
    assert any(row.startswith("QP.RAM.packed -> ") and row.endswith(" -> "+name)
               for row in dep.splitlines()), name
for theorem in ["Physical.two_steps", "Physical.compute", "Physical.decide", "Physical.verifier",
                "ClassicalTM.clauses_of_NP", "ClassicalTM.Machine.encode", "ClassicalTM.Machine.decode",
                "ClassicalTM.Machine.rowFast", "BitModel.split_complete", "QP.Gadget.one_dead"]:
    assert any(row.startswith("ClassicalTM.theorem11 -> ") and row.endswith(" -> "+theorem)
               for row in dep.splitlines()), theorem
with open("audit/names.tsv") as f:
    names = {r["declaration"] for r in csv.DictReader(f, delimiter="\t")}
references = {
    4: "QP.allExists QP.allForall QP.duality QP.mono",
    5: "QP.fixed_pair QP.d_size QP.w_size GuardLanguage.uniformFO Sharing.shared_formulas",
    6: "QP.constants QP.depth_pos",
    7: "QP.least_support QP.least_upper QP.clash",
    8: "QP.local_preservation QP.uniform_preservation",
    9: "QP.scenario_full",
    10: "QP.RAM.proposition10 QP.RAM.packed QP.RAM.instruction_bound QP.RAM.width QP.Cost.returned QP.Cost.solve_cost",
    11: "ClassicalTM.theorem11 ClassicalTM.representations Verification.finalValues",
    12: "QP.finite_boundary QP.Game.negative",
    13: "QP.constant_uniform QP.unary_boundary QP.Small.obstruction",
}
for number, group in references.items():
    assert set(group.split()) <= names, number
assert "Deletion.delete_unused" in names
print("Checked the recorded replays, the machine statements, the supplementary tests and the source index for results 4 through 13.")
