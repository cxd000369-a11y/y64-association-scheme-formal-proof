# Two nonisomorphic realizations of the Y₆₄ intersection table

[中文说明](README.zh-CN.md) · [Mathematical proof](docs/proof.md) · [Verification](docs/verification.md)

**The intersection numbers of Y for N = 64 admit at least two nonisomorphic symmetric association schemes on 1,024 points.** This project proves the assertion in Lean 4 with Mathlib. Both witnesses are executable. They use the same 64-entry table and have three non-diagonal labels of valencies 372, 620 and 31.

The parameter question appears in [Abdukhalikov, Bannai and Suda, Remark (2), p. 13](https://arxiv.org/pdf/0802.1425#page=13). The reference table is [the three intersection matrices on p. 10](https://arxiv.org/pdf/0802.1425#page=10), specialized at $N=64$, $\sqrt N=8$. See also the [published article](https://doi.org/10.1016/j.jcta.2008.07.002). This result concerns the Y table alone. It gives a lower bound of two classes. It makes no classification, novelty or priority claim.

## Run the proof

Use the pinned Lean release through [elan](https://github.com/leanprover/elan) or put Lean 4.24.0 and its Lake on the path. Start in the directory containing `lakefile.toml`. Git and network access are needed for a first installation of the dependencies.

```bash
bash scripts/cache.sh
lake build
lake env lean Audit.lean
```

The first command fetches the relevant Mathlib build cache. The last command imports the finished library from a separate file, checks the expected theorem signatures and prints the definitions and axiom reports. No Python or external solver is used by the proof.

To run the same build and audit plus the two optional Python checks, use `python3 scripts/check.py` with Python 3.10 or later. The recorded [build](logs/build.log), [axioms](logs/axioms.log), [enumeration](logs/enumeration.log) and [versions](logs/versions.log) accompany this source. See [verification notes](docs/verification.md) for the separate Lean4Lean replay and the file checksums.

## Theorem and definitions

In [`Y64/Conclusion.lean`](Y64/Conclusion.lean), the main theorem is

```lean
theorem nonunique :
    ∃ c c' : Fin 1024 → Fin 1024 → Fin 4,
      SymmetricScheme c table ∧ SymmetricScheme c' table ∧ ¬ Isomorphic c c'
```

Here `count c i j x y` is the cardinality of the finite set of all $z$ with $c(x,z)=i$ and $c(z,y)=j$. The [scheme definition](Y64/Scheme.lean) requires a unique label on each ordered pair, nonempty relations, label 0 exactly on the diagonal, symmetry, and the specified counts for every endpoint pair and all labels. `Isomorphic` quantifies over all vertex bijections preserving the labels. The auxiliary result `no_relabeling` also excludes a simultaneous permutation of the labels.

For fixed $i,j$, the columns below give $p_{ij}^h$. Interchanging $i,j$ preserves the row and $p_{0j}^h=p_{j0}^h=[j=h]$. [`paper_entries`](Y64/Parameters.lean) checks all 64 entries against a separate transcription with denominators cleared.

| $ij$ | $h=0$ | $h=1$ | $h=2$ | $h=3$ |
|---|---:|---:|---:|---:|
| 11 | 372 | 100 | 156 | 132 |
| 12 | 0 | 260 | 204 | 240 |
| 13 | 0 | 11 | 12 | 0 |
| 22 | 620 | 340 | 396 | 380 |
| 23 | 0 | 20 | 19 | 0 |
| 33 | 31 | 0 | 0 | 30 |

## How the proof works

Write a vertex as $(t,u)$ with two five-bit vectors. Labels 1, 2 and 3 correspond to Hamming distances 36, 28 and 32 after two fixed zero coordinates are removed. The [origin proof](Y64/Origin.lean) checks the connection to both explicit coordinate choices. Each coloring also has a direct definition from 32 small truth tables, independent of any field theory.

The integral matrix $K=64J-2(d(x,y))_{x,y}$ has row sum 64 on each fibre. Walsh orthogonality gives $K^2=1024K+2048J$. Combining this with the identity and same-fibre matrices yields the entire table by integer arithmetic.

To distinguish the witnesses, compare two rows on a target fibre. For every row there is exactly one other row with identical entries. This forces any isomorphism to act on all within-fibre differences by the same linear map. In the first witness, the parity of the number of label-1 edges in a rectangle then depends only on three differences. Two rectangles with the same three differences must have equal parity in the first witness. In the second witness two such rectangles have opposite parities. [The proof note](docs/proof.md) gives the eight concrete edges and the transport argument.

## Proof boundary

The finite certificates use `decide +kernel`. The computation is checked during type checking. The main theorem reports only `propext`, `Classical.choice` and `Quot.sound`. The source generator, the independent enumeration and the optional second checker are outside the proof dependency graph.

For a separate replay with the standard Lean kernel, run `lake env lean --run scripts/KernelReplay.lean` after building. The [recorded run](logs/kernel-replay.log) checked 5,988 constants starting from an empty environment at trust level 0. Lean4Lean passed both the [module replay](logs/replay.log) and the [full replay](logs/fresh.log) of the audit with its imports. The verification notes explain the checker adaptations and counts.

The repository includes a [license recommendation](LICENSE-NOTE.md).
