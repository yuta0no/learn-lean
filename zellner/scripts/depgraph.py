#!/usr/bin/env python3
"""Generate an interactive HTML dependency graph of the declarations in a Lean file.

    python3 scripts/depgraph.py Zellner/Basic.lean -o _site/index.html

The dependencies are read from the source text: declaration `A` depends on `B` when
the name `B` occurs in the statement or proof of `A`. No Lean build is needed, so
this runs in seconds in CI. Uses of structure fields (`h.nonneg`) are attributed to
the structure through the hypothesis type in the signature.
"""
import argparse
import json
import re
from pathlib import Path

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s:({\[]+)"
)
IDENT = re.compile(r"[^\W\d][\w'.!?]*")
SIG_END = re.compile(r"\s*:=\s*(?:by)?\s*$|\s+where\s*$", re.M)
DEF_KINDS = {"def", "abbrev", "structure", "class", "inductive", "instance"}


def strip_comments(src):
    """Blank out comments (keeping offsets and newlines); return code and block comments."""
    out, blocks, i, n = [], [], 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif src.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            blocks.append((i, j, src[i:j]))
            out.append(re.sub(r"[^\n]", " ", src[i:j]))
            i = j
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        else:
            out.append(src[i])
            i += 1
    return "".join(out), blocks


TEX_ENV = re.compile(
    r"\\begin\{(definition|lemma|theorem)\}\[\\texttt\{(.*?)\}\]\s*(?:\\label\{[^}]*\})?"
    r"(.*?)\\end\{\1\}", re.S)
TEX_MATH = re.compile(r"(\\\[.*?\\\]|\$[^$]*\$)", re.S)


def html_escape(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def tex_to_html(body):
    """Convert the small LaTeX subset used for statements to HTML; math is left for KaTeX."""
    kept = []

    def keep(html):
        kept.append(html)
        return f"\x00{len(kept) - 1}\x00"

    # \texttt{...} (may contain escaped braces and `$\|$`) becomes <code>.
    out, i = [], 0
    while True:
        j = body.find("\\texttt{", i)
        if j < 0:
            out.append(body[i:])
            break
        out.append(body[i:j])
        k, depth = j + 8, 1
        while k < len(body) and depth:
            if body[k] == "\\":
                k += 2
                continue
            depth += {"{": 1, "}": -1}.get(body[k], 0)
            k += 1
        text = body[j + 8:k - 1].replace("$", "").replace("\\|", "‖")
        text = re.sub(r"\\([_{}#%&])", r"\1", text)
        out.append(keep(f"<code>{html_escape(text)}</code>"))
        i = k
    body = "".join(out)

    body = "".join(keep(html_escape(part)) if n % 2 else part
                   for n, part in enumerate(TEX_MATH.split(body)))
    body = html_escape(body)
    body = re.sub(r"\\begin\{(?:itemize|description)\}", "<ul>", body)
    body = re.sub(r"\\end\{(?:itemize|description)\}", "</ul>", body)
    body = body.replace("\\begin{enumerate}", "<ol>").replace("\\end{enumerate}", "</ol>")
    body = re.sub(r"\\item\[([^\]]*)\]", r'<li><span class="tag">\1</span> ', body)
    body = body.replace("\\item", "<li>")
    body = re.sub(r"\\emph\{([^{}]*)\}", r"<em>\1</em>", body)
    body = "".join(f"<p>{para.strip()}</p>" for para in re.split(r"\n\s*\n", body) if para.strip())
    return re.sub("\x00(\\d+)\x00", lambda m: kept[int(m.group(1))], body)


def parse_tex(path):
    """Statements keyed by Lean name, from `\\begin{lemma}[\\texttt{name}] ... \\end{lemma}`."""
    src = Path(path).read_text(encoding="utf-8")
    return {re.sub(r"\\(.)", r"\1", m.group(2)): tex_to_html(m.group(3)) for m in TEX_ENV.finditer(src)}


def parse(path):
    src = Path(path).read_text(encoding="utf-8")
    code, blocks = strip_comments(src)
    lines = code.split("\n")
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line) + 1)

    # Top-level commands start at column 0; a declaration runs until the next one.
    starts = [i for i, line in enumerate(lines) if line and not line[0].isspace()]
    decls = []
    for k, i in enumerate(starts):
        m = DECL.match(lines[i])
        if not m:
            continue
        end = starts[k + 1] if k + 1 < len(starts) else len(lines)
        while end > i + 1 and not lines[end - 1].strip():
            end -= 1
        decls.append({"kind": m.group(1), "id": m.group(2), "start": i, "end": end})

    module_doc, sections = "", []
    for a, _, text in blocks:
        if not text.startswith("/-!"):
            continue
        body = text[3:-2].strip()
        if "\n" in body and not sections and not module_doc:
            module_doc = body
        elif "\n" not in body:
            sections.append((a, body))

    names = {d["id"] for d in decls}
    nodes, edges = [], []
    for d in decls:
        a, b = offsets[d["start"]], offsets[d["end"]] - 1
        body_code, body_src = code[a:b], src[a:b]

        stmt = body_src
        if d["kind"] not in DEF_KINDS or d["kind"] == "instance":
            m = SIG_END.search(body_code)
            if m:
                stmt = body_src[: m.start()]

        doc = ""
        for _, e, text in blocks:
            if text.startswith("/--") and e <= a and not src[e:a].strip():
                doc = text[3:-2].strip()

        section = ""
        for pos, title in sections:
            if pos < a:
                section = title

        deps = []
        for tok in IDENT.findall(body_code):
            parts = tok.split(".")
            for j in range(len(parts), 0, -1):
                cand = ".".join(parts[:j])
                if cand in names:
                    if cand != d["id"] and cand not in deps:
                        deps.append(cand)
                    break
        edges += [[dep, d["id"]] for dep in deps]
        nodes.append({
            "id": d["id"],
            "kind": d["kind"],
            "isDef": d["kind"] in DEF_KINDS,
            "section": section,
            "doc": doc,
            "stmt": stmt.rstrip(),
            "line": d["start"] + 1,
            "endLine": d["end"],
        })

    order, seen = [], set()
    for nd in nodes:
        if nd["section"] not in seen:
            seen.add(nd["section"])
            order.append(nd["section"])
    return {"nodes": nodes, "edges": edges, "sections": order, "moduleDoc": module_doc}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("lean_file")
    ap.add_argument("-o", "--output", default="_site/index.html")
    ap.add_argument("--title", help="page title (default: the file name)")
    ap.add_argument("--source-url", default="",
                    help="URL of the Lean file on GitHub; nodes link to their lines")
    ap.add_argument("--tex", help="LaTeX file with one statement per declaration, each in "
                    r"\begin{lemma}[\texttt{name}] ... \end{lemma} (or definition/theorem)")
    ap.add_argument("--page", action="append", default=[], metavar="HTML",
                    help="extra HTML page to publish next to the graph and link from its header "
                    "(repeatable); the link text is the page's <title>")
    ap.add_argument("--json", action="store_true", help="print the graph as JSON and exit")
    args = ap.parse_args()

    data = parse(args.lean_file)
    data["title"] = args.title or Path(args.lean_file).name
    data["sourceUrl"] = args.source_url
    tex = parse_tex(args.tex) if args.tex else {}
    for node in data["nodes"]:
        node["tex"] = tex.get(node["id"], "")
    missing = [n["id"] for n in data["nodes"] if tex and not n["tex"]]
    if missing:
        print("no LaTeX statement for: " + ", ".join(missing))
    pages = [Path(f) for f in args.page]
    data["links"] = []
    for page in pages:
        m = re.search(r"<title>(.*?)</title>", page.read_text(encoding="utf-8"), re.S)
        data["links"].append({"href": page.name, "title": m.group(1).strip() if m else page.stem})
    if args.json:
        print(json.dumps(data, ensure_ascii=False, indent=1))
        return

    template = (Path(__file__).parent / "depgraph.template.html").read_text(encoding="utf-8")
    payload = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    html = template.replace("/*__DATA__*/null", payload).replace(
        "__TITLE__", data["title"].replace("&", "&amp;").replace("<", "&lt;"))
    out = Path(args.output)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(html, encoding="utf-8")
    for page in pages:
        (out.parent / page.name).write_bytes(page.read_bytes())
    print(f"{out}: {len(data['nodes'])} declarations, {len(data['edges'])} edges")


if __name__ == "__main__":
    main()
