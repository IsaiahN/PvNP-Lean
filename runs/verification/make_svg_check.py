from pathlib import Path
svg = Path('problem_space_graph.svg').read_text(encoding='utf-8')
i = svg.find('<svg')
j = svg.rfind('</svg>') + len('</svg>')
body = svg[i:j]
html = '<!DOCTYPE html><html><head><meta charset="utf-8"><title>svg check</title></head><body id="wrapper">' + body + '</body></html>'
Path('svg_check.html').write_text(html, encoding='utf-8')
print('svg_check.html written, svg bytes:', len(body))
