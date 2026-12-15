"""Independent direct graph check. Python 3.10+, no libraries."""
from collections import Counter
from pathlib import Path
import re
root = Path(__file__).resolve().parent
lines = (root / "all.log").read_text(encoding="ascii").splitlines()
cases = 0
for i, line in enumerate(lines):
    if not line.startswith("FOUND"):
        continue
    n, k, d = map(int, re.fullmatch(r"FOUND n=(\d+) k=(\d+) d=(-?\d+)", line).groups())
    q = 2*n-1
    A, B = [set(map(int, row[2:].rstrip(",").split(","))) for row in lines[i+1:i+3]]
    assert len(A) == n-1+d and len(B) == n-1 and 0 not in A
    assert A == {-a % q for a in A} and B <= set(range(q))
    red = []
    for v in range(2*q):
        z = 0
        for w in range(2*q):
            if v == w:
                continue
            if v < q and w < q:
                edge = (w-v) % q in A
            elif v >= q and w >= q:
                edge = (w-v) % q not in A
            else:
                edge = (abs(v-w) % q) in B
            z |= int(edge) << w
        red.append(z)
    mask = (1 << (2*q)) - 1
    blue = [mask ^ z ^ (1 << v) for v,z in enumerate(red)]
    R, D = Counter(), Counter()
    for v in range(2*q):
        for w in range(v):
            assert (red[v] >> w) & 1 == (red[w] >> v) & 1
            if (red[v] >> w) & 1:
                R[(red[v] & red[w]).bit_count()] += 1
            else:
                D[(blue[v] & blue[w]).bit_count()] += 1
    assert max(R) <= n-2 and max(D) <= n-1
    print(f'n={n}, k={k}, pairs={sum(R.values())+sum(D.values())}, max red={max(R)}, max blue={max(D)}')
    cases += 1
assert cases == 4

