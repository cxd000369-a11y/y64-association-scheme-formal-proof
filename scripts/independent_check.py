#!/usr/bin/env python3
"""Independent end-to-end check. No imports from the generator.

The program uses a logarithm table and sums the ten conjugate products.
It builds words in original coordinate order, compares them with the
packed Lean data, and counts all sixteen intersections of every ordered
pair of vertices. Python is not in the Lean proof's trusted base.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys


if not __debug__:
    sys.exit('Use normal Python, without -O or PYTHONOPTIMIZE.')

W = range(32)
POINTS = range(1024)
S = range(4)
FULL = (1 << 1024) - 1
DATA = Path(__file__).resolve().parents[1] / 'Y64' / 'Data.lean'
MASKS = {name: int(value, 16) for name, value in
         re.findall(r'def (\w+) : Nat := (0x[0-9a-f]+)', DATA.read_text(encoding='utf-8'))}

# X generates the multiplicative group. X^5 = X^2 + 1.
EXP = [1]
for k in range(31):
    x = EXP[-1]
    EXP.append(((x << 1) & 31) ^ (5 if x & 16 else 0))
assert set(EXP) == set(range(1,32)) and EXP[-1] == 1
LOG = {v:k for k,v in enumerate(EXP[:-1])}


def times(a, b):
    return EXP[(LOG[a] + LOG[b]) % 31] if a and b else 0


def parity(n):
    return n.bit_count() & 1


def two_bits(z):
    conj = [z]
    for _ in range(4):
        conj.append(times(conj[-1], conj[-1]))
    tr = 0
    e2 = 0
    for i, a in enumerate(conj):
        tr ^= a
        for b in conj[:i]:
            e2 ^= times(a,b)
    assert tr in (0,1) and e2 in (0,1)
    return tr, e2


COEFS = list(map(two_bits,W))


def form(a,v):
    tr, e = COEFS[times(a, v & 31)]
    return e ^ (tr & (v >> 5))


def word_list(mark):
    basis = [1 << j for j in range(6) if 1 << j != mark]
    positions = [sum(b for i,b in enumerate(basis) if (x >> i) & 1) for x in W]
    assert set(positions + [x ^ mark for x in positions]) == set(range(64))
    words = [None]*1024
    mask = MASKS['marked' + str(mark)]
    for a in W:
        q = [form(a,v) for v in range(64)]
        t = sum((q[mark] ^ q[b] ^ q[b ^ mark]) << i for i,b in enumerate(basis))
        for u in W:
            lin = positions[u] | (mark if q[mark] else 0)
            word = sum((q[v] ^ parity(lin & v)) << v for v in range(64))
            assert (word & (1 | (1 << mark))) == 0
            index = t*32 + u
            assert words[index] is None
            words[index] = word
            # Compare all 64 bits with the Lean representation in the new order.
            for c in range(2):
                actual = sum(((word >> (v ^ (mark*c))) & 1) << x
                             for x,v in enumerate(positions))
                char = (MASKS['characters'] >> (32 * (u ^ (c*t)))) & 0xffffffff
                assert char == sum(parity(i & (u ^ (c*t))) << i for i in W)
                assert actual == ((mask >> (32*t)) & 0xffffffff) ^ char
    assert len(set(words)) == 1024
    return words


def parameters():
    # B_i, row j, column h. This table includes the diagonal rules.
    rows = [[(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)],
            [(0,1,0,0), (372,100,156,132), (0,260,204,240), (0,11,12,0)],
            [(0,0,1,0), (0,260,204,240), (620,340,396,380), (0,20,19,0)],
            [(0,0,0,1), (0,11,12,0), (0,20,19,0), (31,0,0,30)]]
    return [[rows[i][j][h] for i in S for j in S] for h in S]


def relations(words):
    label = {0:0, 36:1, 28:2, 32:3}
    C = [bytes(label[(x^y).bit_count()] for y in words) for x in words]
    masks = []
    for x, row in enumerate(C):
        m = [0]*4
        for y, h in enumerate(row):
            assert (h == 0) == (x == y)
            assert (h in (0,3)) == (x//32 == y//32)
            assert C[y][x] == h
            m[h] |= 1 << y
        assert [a.bit_count() for a in m] == [1,372,620,31]
        assert sum(m) == FULL
        masks.append(m)
    return C, masks


def count_all(C, masks):
    expected = parameters()
    pairs = Counter()
    for x, left in enumerate(masks):
        for y, right in enumerate(masks):
            actual = [(a & b).bit_count() for a in left for b in right]
            h = C[x][y]
            assert actual == expected[h], (x,y,h,actual,expected[h])
            pairs[h] += 1
    assert [pairs[i] for i in S] == [k*1024 for k in (1,372,620,31)]
    print('ordered pairs by label', list(pairs[i] for i in S))
    print('intersection counts checked', 16*sum(pairs.values()))


def invariants(mark,C,masks):
    polar = [set() for _ in W]
    for t in W:
        for s in W:
            if t == s:
                continue
            d = t ^ s
            rows = [(masks[32*t+u][1] >> (32*s)) & 0xffffffff for u in W]
            assert len(set(rows)) == 16
            assert all(rows[u] == rows[u^d] for u in W)
            q = [(C[32*t][32*s+v] == 1) for v in W]
            assert all((C[32*t+u][32*s+v] == 1) == q[u^v] for u in W for v in W)
            for i in (1,2,4,8,16):
                for u in W:
                    if u & i:
                        q[u] ^= q[u^i]
            assert all(not q[i] for i in W if i.bit_count() > 2)
            polar[d].add(tuple(q[i] for i in W if i.bit_count() == 2))
            if mark == 32:
                aff = (MASKS['affine'] >> (6*(t*32+s))) & 63
                assert aff == (int(q[0]) << 5) + sum(int(q[i])*i for i in (1,2,4,8,16))
                for i in range(4):
                    row = (MASKS['rows'] >> (20*d + 5*i)) & 31
                    assert row == sum(int(q[(1 << i) | (1 << j)]) << j for j in range(i+1,5))
    hist = dict(sorted(Counter(len(s) for s in polar[1:]).items()))
    assert hist == ({1:31} if mark == 32 else {8:15,16:16})
    print('distinct polar forms per difference, histogram', hist)
    rectangles = [[C[t*32+u][s*32+v] for v in (0,16) for u in (0,2)]
                  for t,s in [(0,1),(2,3)]]
    odd = [r.count(1) % 2 for r in rectangles]
    assert (odd[0] == odd[1]) == (mark == 32)
    if mark == 1:
        assert rectangles == [[2,2,2,2],[2,2,2,1]]
    print('rectangle labels', rectangles, 'parities', odd)


def main():
    for mark in (32,1):
        print('mark',mark)
        words = word_list(mark)
        print('words, original coordinates, uint64 little-endian, SHA-256',
              sha256(b''.join(x.to_bytes(8,'little') for x in words)).hexdigest())
        C,masks = relations(words)
        print('labels, row-major uint8, SHA-256',sha256(b''.join(C)).hexdigest())
        count_all(C,masks)
        invariants(mark,C,masks)
    print('PASS: both finite witnesses, all 33,554,432 ordered intersection counts.')


if __name__ == '__main__':
    main()
