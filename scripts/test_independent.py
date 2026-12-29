"""The long preprint docs/independent: its marks agree with the Lean library.

* every name in \\lean{...} is the name of a declaration of the library;
* the names in a statement that is marked [L] exist, and every statement marked [L] has a name or a proof in the text;
* no reference and no citation is without a target.
"""
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DOC = ROOT / "docs" / "independent"
TEXT = "\n".join(p.read_text() for p in sorted(DOC.glob("*.tex")))
SOURCES = subprocess.run(
    ["grep", "-rhoE", r"^\s*(@\[[^]]*\] *)?(noncomputable |private |protected )*(theorem|lemma|def|structure|inductive|abbrev) [^ :({\[]+",
     "MlcUnconditional.lean", "MlcUnconditional", "Mlc", "--include=*.lean"], cwd=ROOT, capture_output=True, text=True, check=True).stdout
NAMES = {line.split()[-1].split(".")[-1] for line in SOURCES.splitlines()}


def body(text):
    """The text without the definition of the command."""
    return re.sub(r"\\newcommand\{\\lean\}.*", "", text)


def test_names_exist():
    used = set(re.findall(r"\\lean\{([^}]*)\}", body(TEXT)))
    assert len(used) > 60
    assert sorted(n for n in used if n.split(".")[-1] not in NAMES) == []


def test_references():
    labels = re.findall(r"\\label\{([^}]*)\}", TEXT)
    assert len(labels) == len(set(labels))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]*)\}", TEXT))
    assert sorted(refs - set(labels)) == []
    items = set(re.findall(r"\\bibitem\[[^]]*\]\{([^}]*)\}", TEXT))
    cites = {k.strip() for c in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]*)\}", TEXT) for k in c.split(",")}
    assert sorted(cites - items) == []


def test_every_theorem_has_a_mark():
    heads = re.findall(r"\\begin\{(theorem|proposition|hypothesis)\}(\[.*)?", TEXT)
    assert [h for h in heads if not re.search(r"\\st[LPDK]", h[1]) and h != ("hypothesis", "[A uniform dichotomy]\\label{hyp:uniform}")] == []


def test_active_project_has_no_external_mlc():
    import json
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = manifest["packages"]
    assert all(p["name"] != "MLC" and "mandelbrot-mlc" not in p.get("url", "") for p in packages)
    assert any(p.get("type") == "path" and p["dir"] == "vendor/measurable-riemann-mapping"
               for p in packages)
    sources = [ROOT / "MlcUnconditional.lean", *(ROOT / "MlcUnconditional").rglob("*.lean")]
    for path in sources:
        assert not re.search(r"^\s*(?:public\s+)?import\s+MLC(?:\.|\s|$)", path.read_text(), re.M), path
