"""Build the standalone reader from the committed paper (Pandoc + BeautifulSoup)."""
from pathlib import Path
from subprocess import check_output
import re
from bs4 import BeautifulSoup

root = Path(__file__).resolve().parent
rev = check_output(['git', 'log', '-1', '--format=%H', '--', 'PAPER.md', 'slim', 'checks', 'experiments', 'proof', 'archive', 'verification.txt'], cwd=root, text=True).strip()
if not rev:
    raise SystemExit('Commit the source before rebuilding the reader.')
repo = 'https://github.com/npowell88/universally-preferable-behaviour/blob/' + rev + '/'
source = (root/'PAPER.md').read_text()
# Keep each numbered reference in its own paragraph, including on small screens.
source = re.sub(r'(?<!\n)\n(?=\[\d+\] https:)', '\n\n', source)
html = check_output(['pandoc','--from=gfm','--to=html5','--wrap=none','--fail-if-warnings'], input=source, text=True)
body = BeautifulSoup(html, 'html.parser')
for a in body.select('a[href]'):
    dest = str(a['href'])
    if dest.startswith(('https:', 'http:', '#')):
        continue
    path = dest.split('#')[0]
    if not (root/path).is_file():
        raise ValueError(dest)
    a['href'] = repo + dest
for p in body.select('p'):
    m = re.match(r'^\[(\d+)\] https:', p.get_text())
    if m:
        p['id'] = 'ref-' + m[1]
for text in list(body.find_all(string=re.compile(r'\[\d+\]'))):
    if text.find_parent(id=re.compile('^ref-')) or not text.parent or text.parent.name in ('code','a'):
        continue
    pieces = re.split(r'\[(\d+)\]', str(text))
    for index, part in enumerate(pieces):
        if index % 2:
            link = body.new_tag('a', href='#ref-' + part)
            link.string = '[' + part + ']'
            text.insert_before(link)
        elif part:
            text.insert_before(part)
    text.extract()
for tag in body.select('h1,h2,h3,p,blockquote,ul,ol,pre,table'):
    tag.insert_after('\n')
nav = BeautifulSoup('<nav aria-label="Contents"></nav>', 'html.parser').nav
assert nav is not None
for heading in body.select('h2'):
    link = body.new_tag('a', href='#' + str(heading['id']))
    link.string = heading.get_text()
    nav.append(link)
style = '''
*{box-sizing:border-box}body{margin:0;background:#faf8f1;color:#162e30;font:1.2rem/1.66 Georgia,serif;overflow-wrap:anywhere}
header,footer,nav,h1+p,summary{font:500 .93rem/1.45 system-ui,sans-serif}
header,footer{display:flex;align-items:center;justify-content:space-between;gap:1rem;max-width:64rem;margin:auto;padding:1.4rem 0;border-bottom:1px solid #bdc9bf}
header b{letter-spacing:.14em;font-size:.76rem;color:#8b3b24}a{color:#07615f;text-underline-offset:.18em;text-decoration-thickness:1px}a:hover{color:#8b3b24}
main{max-width:43rem;margin:3.5rem auto 6rem}body{padding:0 6vw}h1,h2,h3{line-height:1.13;font-weight:500;letter-spacing:-.028em;text-wrap:balance;scroll-margin:1rem}
h1{font-size:clamp(2.15rem,5.2vw,3.85rem);margin:0}h1+p{color:#8b3b24;margin:1.25rem 0 2rem}h2{border-top:1px solid #bdc9bf;padding-top:1.4rem;margin:3rem 0 1.4rem;font-size:2.1rem}h3{font-size:1.6rem;margin:2.6rem 0 1rem}blockquote{margin:1.7em 0;padding:.2em 1.25em;background:#ebefe8;border-left:3px solid #19726a}p{margin:1em 0}code{font-size:.83em}pre{white-space:pre-wrap;overflow-wrap:anywhere;background:#e9eee7;padding:1em}table{display:block;overflow-x:auto;font-size:.93em;border-collapse:collapse}td,th{border-bottom:1px solid #bdc9bf;padding:.4em .65em}summary{cursor:pointer;color:#075f5f;font-weight:650}nav{display:grid;gap:.55rem;margin-top:1rem}details{border-top:1px solid #bdc9bf;padding:1rem 0}details+h2{margin-top:0}p[id^=ref-]{font-size:1rem}a[href^='#ref-']{font: .72em system-ui;vertical-align:super}footer{border-top:1px solid #bdc9bf;border-bottom:none}:target{scroll-margin-top:1em}p:target{background:#f6eac8}
@media(max-width:600px){main{margin-top:2rem}body{font-size:1.1rem}h2{font-size:1.75rem}header{font-size:.82rem}}
@media print{header,footer,details{display:none}body{padding:0;background:white;color:black;font-size:11pt}main{max-width:none;margin:0}h1{font-size:28pt}h2,h3{break-after:avoid}a{color:inherit}blockquote,pre{break-inside:avoid}}
'''
contents = BeautifulSoup('<details><summary>Contents</summary></details>', 'html.parser').details
assert contents is not None and body.h2 is not None and body.h1 is not None
contents.append(nav)
body.h2.insert_before(contents)
out = f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{body.h1.get_text()}</title><style>{style}</style></head>
<body id="top"><header><b>UPB / 0.7</b><a href="#paper">Read paper ↓</a><a href="{repo}slim/Imposition.lean">Lean proof ↗</a></header>
<main tabindex="-1" id="paper">{body}</main>
<footer><a href="#top">Back to top ↑</a><a href="{repo}PAPER.md">Manuscript · {rev[:8]}</a></footer></body></html>
'''
(root/'docs').mkdir(exist_ok=True)
(root/'docs/index.html').write_text(out)
