#!/usr/bin/env python3
"""QA controls for the Erdős 902 package.

Positive controls: Challenge.lean and Solution.lean carry identical
definition bodies and the identical theorem signature for
erdos_902.variants.f_two; Solution.lean has no sorry / native_decide /
extra axiom declarations.
Negative (falsifier) controls: the checker must reject mutated
signatures (f 2 = 6 and f 2 = 8), a mutated definition body, and a
sorry injection — verified by self-test below, so a checker that
cannot fail is not shipped.
Boundary control: the exact statement is f 2 = 7 (not <=, not f 1/f 3).
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

DEFS = ["IsTournament", "HasPropertyS", "f"]
THEOREM_SIG = "theorem erdos_902.variants.f_two : f 2 = 7"


def extract(text, name):
    pat = re.compile(
        r"^(?:noncomputable\s+)?def\s+" + re.escape(name) + r"\b.*?(?=^\S|\Z)",
        re.M | re.S,
    )
    m = pat.search(text)
    if not m:
        raise SystemExit("FAIL: definition %s not found" % name)
    return re.sub(r"\s+", " ", m.group(0)).strip()


def check(challenge, solution):
    errors = []
    for name in DEFS:
        if extract(challenge, name) != extract(solution, name):
            errors.append("definition %s differs Challenge vs Solution" % name)
    for label, text in [("Challenge", challenge), ("Solution", solution)]:
        if THEOREM_SIG not in text:
            errors.append("%s: exact signature missing" % label)
    code = re.sub(r"/-.*?-/", "", solution, flags=re.S)
    code = re.sub(r"--.*", "", code)
    for bad in ["sorry", "native_decide", "axiom ", "admit"]:
        if bad in code:
            errors.append("Solution: forbidden token %r present" % bad)
    return errors


def main():
    challenge = (ROOT / "Challenge.lean").read_text()
    solution = (ROOT / "Solution.lean").read_text()
    errors = check(challenge, solution)
    if errors:
        for e in errors:
            print("FAIL:", e)
        return 1
    print("OK: definitions + signature match; no sorry/native_decide/admit/axiom")
    mutations = [
        ("signature f 2 = 6", solution.replace("f 2 = 7", "f 2 = 6")),
        ("signature f 2 = 8", solution.replace("f 2 = 7", "f 2 = 8")),
        ("definition", solution.replace("E.card = n", "E.card = n + 1")),
        ("sorry injection", solution + "\ntheorem bogus : True := by sorry\n"),
    ]
    for label, mut in mutations:
        if not check(challenge, mut):
            print("FAIL: falsifier control — %s accepted" % label)
            return 1
    print("OK: falsifier controls reject mutated signature/definition/sorry")
    return 0


if __name__ == "__main__":
    sys.exit(main())
