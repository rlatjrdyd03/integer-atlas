"""Small independent integer references, not the production algorithms."""
import contextlib
import io
import json
import runpy
from pathlib import Path

with contextlib.redirect_stdout(io.StringIO()):
    reference = runpy.run_path(str(Path(__file__).with_name('taxonomy.py')))
samples = list(range(1, 513)) + [697, 1210, 1568, 2020, 2835, 4752, 21200]
print(json.dumps([
    {'n': n, 'expected': reference['classify'](n)[0],
     'factors': [{'pStr': str(p), 'exp': e} for p, e in reference['factors'](n)]}
    for n in samples
]))
