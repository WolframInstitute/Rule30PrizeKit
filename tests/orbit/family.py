"""Independent finite verification of Forecast.problem1_of_fixed witness.

Usage: python3 -B family.py ages.txt
Bits of the full singleton row at time t are indexed by t minus position.
All potential exterior perturbations are tested by scalar rule-table lookup.
The tested Family size supplies only a finite lower bound on T+h.
"""
from collections import Counter
from pathlib import Path
import sys

report = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent/'ages.txt'
line, = [s for s in report.read_text().splitlines() if s.startswith("fixed prediction witness ")]
length, k, d, ref, ages = line.split()[3:]
length, k, d, ref = map(int, (length, k, d, ref))
ages = list(map(int, ages.split(',')))
assert (length,k,d,ref) == (1060,4,12,10)
assert length == len(ages) == len(set(ages)) and min(ages) >= d
reference = tuple(ref >> j & 1 for j in range(k))
print("Witness count, k, d, reference", length,k,d,ref)
print("Age range",min(ages),max(ages),"east (+1 through +k)", ''.join(map(str,reference)))

# In this orientation the new bit j is obtained from j, j-1, j-2.
# Generate the true singleton row without cropping any cells during evolution.
idx = {x+t for x in ages for t in range(d+1)}
R = {}
z = 1
for t in range(max(idx)+1):
    if t in idx:
        R[t] = tuple(z >> (t-i) & 1 for i in range(-d,d+1))
    z = z ^ ((z<<1) | (z<<2))

# The radius-d past cone of the center through tick d uses initial sites
# -d..d only. All sites <=k are fixed, all d-k others vary independently.
rule = tuple((30>>j)&1 for j in range(8))
alternatives = [tuple(v>>j&1 for j in range(d-k)) for v in range(1<<(d-k))]
words, traces = set(),set()
outcomes = Counter()
for x in ages:
    row = R[x]
    assert row[d+1:d+k+1] == reference
    west = tuple(row[d-j] for j in range(1,d+1))
    assert west not in words
    words.add(west)
    target = tuple(R[x+t][d] for t in range(d+1))
    assert target not in traces
    traces.add(target)
    j = k
    for t in range(d):
        assert 0 <= j <= k
        if R[x+t][d+j] == 0:
            j -= 1
    assert j >= 0
    outcomes[j] += 1
    for alt in alternatives:
        cur = row[:d+k+1] + alt
        assert cur[d] == target[0]
        for t in range(1,d+1):
            cur = tuple(rule[4*a+2*b+c] for a,b,c in zip(cur,cur[1:],cur[2:]))
            assert cur[d-t] == target[t], (x,alt,t)
            if alt == row[d+k+1:]:
                assert cur == R[x+t][t:2*d+1-t]
print("Distinct west (+distance indices 1 through d)",len(words))
print("Distinct center traces (delays 0 through d inclusive)",len(traces))
print("Basin.edge endpoints and multiplicities",sorted(outcomes.items()))
print("All initial exterior choices per age",len(alternatives))
print("All scalar cones",length*len(alternatives))
print("Center equalities including delay 0 and d",length*len(alternatives)*(d+1))
print("Finite audit passed. This checks a single family, without any unbounded-growth conclusion.")
