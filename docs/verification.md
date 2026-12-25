# Reproducing the checks

## Toolchain

The release uses [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) with its bundled Lake. Mathlib is fixed to [commit f897ebcf](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). [The manifest](../lake-manifest.json) pins all transitive package revisions. The verification environment used the official x86-64 Linux release. Its compressed archive had SHA-256 `b14f5e5159219dd1a1956c3b806813319f5e94ccd5bdfd56f54520609a5bb5ec`.

Start in the extracted project directory. If `sha256sum` is available, run `sha256sum -c SHA256SUMS` to check every distributed file other than the checksum list itself. The list detects file changes relative to the supplied manifest.

## Main proof

```bash
lean --version
lake --version
bash scripts/cache.sh
lake build
lake env lean Audit.lean
```

The cache step downloads the imported Mathlib modules and their dependencies. It is optional if those modules have already been built. The library in this archive is supplied as source. To rebuild only the local project, start with a fresh extraction. Keep `lean-toolchain` and `lake-manifest.json` unchanged.

The [audit file](../Audit.lean) imports the completed library. The first three examples require the explicit existential theorem on `Fin 1024` and the original filtered-cardinality equations for each witness. It also prints the definitions and the axioms of key results. In the [recorded output](../logs/axioms.log), the main statements have exactly `propext`, `Classical.choice` and `Quot.sound`. There are no custom axioms or gaps. The finite computations use kernel reduction. No result depends on a compiler evaluation axiom.

The script below runs the build, checks the axiom reports against this allow-list and executes both supplemental Python programs. It requires Python 3.10 or newer with the standard library. An optional `--record` argument creates a new directory and saves each command's output. The bundled logs are left intact.

```bash
python3 scripts/check.py --record ../y64-my-run
```

The two Python checks can be omitted with `--lean-only`. The core commands `lake build` and `lake env lean Audit.lean` also work by themselves.

## Recorded clean run

The project sources were extracted into a directory with no prior Lake build. The [cache log](../logs/cache.log) records the first-time dependency setup. The [normal build](../logs/build.log) compiled all 13 local modules and reported 947 Lake jobs including dependencies. The [consumer log](../logs/axioms.log) contains 29 axiom reports. Both that output and the [independent finite check](../logs/enumeration.log) were byte-identical to the corresponding outputs from a separate working build. The [result log](../logs/result.log) records command success. Version and revision details are in [versions.log](../logs/versions.log).

All 13 compiled local modules also matched byte for byte in those two builds. After building, `sha256sum -c logs/compiled.log` checks the [recorded module hashes](../logs/compiled.log). These fingerprints describe the pinned Linux environment. Other platforms can have different binary output. The source archive contains no compiled modules.

## What is checked where

| Question | Evidence |
|---|---|
| Are the labels and the cardinality quantifiers the intended ones? | [Scheme.lean](../Y64/Scheme.lean) and the explicit consumer types in [Audit.lean](../Audit.lean) |
| Do all 64 parameters agree with the formulas? | [Parameters.lean](../Y64/Parameters.lean) clears denominators at 64 and 8. Reading the PDF into formulas remains a human transcription step. |
| Are the packed literals correct for the two marked-coordinate choices? | [Origin.lean](../Y64/Origin.lean) proves equality for each coordinate and each point, including the two removed positions. |
| What do the Boolean checks entail? | [Reflection.lean](../Y64/Reflection.lean) proves elimination for a bounded traversal. Its raw arithmetic agrees with `dist` and `predicted` by definitional equality. |
| Why are all endpoint pairs covered? | [Signs.lean](../Y64/Signs.lean) gives the distance identity, [Harmonic.lean](../Y64/Harmonic.lean) proves the matrix identities and [Intersections.lean](../Y64/Intersections.lean) proves the cardinality equations. |
| Why is every possible isomorphism excluded? | [Matching.lean](../Y64/Matching.lean) derives the common change of differences, then [Rectangle.lean](../Y64/Rectangle.lean) transports the two rectangles. |
| How are the two concrete schemes placed on 1,024 consecutively numbered vertices? | [Conclusion.lean](../Y64/Conclusion.lean) uses an explicit product equivalence and transports each count by a bijection of finite sets. |

The finite scan covers $32^3$ triples per witness, with a conditional for the diagonal-fibre case. Its first branch also verifies the quadratic and affine masks. When $t=s$ the within-fibre calculation is a theorem of orthogonality. The test does not sample endpoints or assume a group acts transitively.

## Replaying the proof dependencies with the stock kernel

After the build, run the following optional command. It needs only the normal project dependencies.

```bash
lake env lean --run scripts/KernelReplay.lean
```

[KernelReplay.lean](../scripts/KernelReplay.lean) reads the types and bodies of all local logical constants, follows their dependencies and includes mutually defined inductive families. It rejects unexpected axioms and runtime-only dependencies. It then passes these declarations to [Lean's own replay routine](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Replay.lean), starting with an empty environment at trust level 0. It preserves module boundaries to keep private names separate. A single kernel declaration generates all four quotient constants. The program checks each selected name, type and available body against the resulting environment.

The [recorded run](../logs/kernel-replay.log) started with 453 local logical constants, including constructors and recursors. It rechecked a total of 5,988 constants from 234 modules. The only axiom declarations in this set were `propext`, `Classical.choice` and `Quot.sound`. This route checks the actual proof dependencies without treating imported theorems as unexamined assumptions. It uses the same Lean kernel as the original build.

## Secondary Lean checker

The optional [Lean4Lean](https://github.com/digama0/lean4lean) executable replays compiled declarations using a kernel implementation written in Lean. It is derived from the C++ kernel and shares implementation ideas with it. Treat this replay as a second check with common dependencies. It does not establish soundness of Lean itself. The checker skips unsafe and partial declarations according to its upstream rules.

Run from the project root after the main build. The first command creates a fresh sibling checkout and requires network access. The checker is excluded from the package's Lake dependencies.

```bash
python3 scripts/build_checker.py ../lean4lean-y64
bash scripts/replay.sh ../lean4lean-y64
bash scripts/replay.sh ../lean4lean-y64 --fresh
```

The [setup script](../scripts/build_checker.py) checks out [93abda08](https://github.com/digama0/lean4lean/tree/93abda080b30139fa84ae92a16367cfeff5639f5), pins the 4.24 toolchain and matching Batteries revision, and checks the hashes of the five edited files before building. Its two source-level adaptations are explicit.

1. Open the private `mainModule?` accessor in the environment import code and call it by name. The older field notation fails to elaborate under Lean 4.24.
2. In the `--fresh` driver, pass the chosen module to `withImportModules`. The pinned driver supplied an empty array, which omitted the target and failed the quotient initialization check.

There are no edits to the type checker, reduction rules, declaration validation or quotient checks. The ordinary replay processes each project module from its imported environment. The longer `--fresh` mode asks the checker to start with an empty kernel environment and replay declarations in `Audit` and its import closure. [Checker build](../logs/checker-build.log) · [Module replay](../logs/replay.log).

## Interpreting the replay counts

The [full replay](../logs/fresh.log) successfully processed `Audit` with its transitive imports. The [inventory](../logs/inventory.log) counts 2,532 modules including `Audit`, with 197,477 declaration units after grouping each inductive family and the quotient package. The checker reports 197,480 calls. Its [driver](https://github.com/digama0/lean4lean/blob/93abda080b30139fa84ae92a16367cfeff5639f5/Main.lean#L203-L206) calls the quotient initializer for each of `Quot`, `Quot.mk`, `Quot.ind` and `Quot.lift`. The first call installs all four constants. [The next three return the existing environment](https://github.com/digama0/lean4lean/blob/93abda080b30139fa84ae92a16367cfeff5639f5/Lean4Lean/Quot.lean#L38-L40). This accounts for the difference. The full run took approximately 51 minutes on the verification machine.

Lean4Lean reports 444 checked declarations for the 13 local modules. The count groups an inductive family into one replay unit. Its constructors and recursors are checked against the generated ones. The verbose log includes both total recursive definitions, `bits` and `scan`, and the proofs that use them.

Lean also [generates auxiliary definitions](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Compiler/Old.lean#L43-L53) for the compilation of [structurally recursive functions](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Elab/PreDefinition/Structural/Main.lean#L190-L203). Here those names end in `bits._unsafe_rec` and `scan._unsafe_rec`. Both have partial status and are skipped by Lean4Lean. The following optional diagnostic lists all local exclusions, checks that each has a total counterpart, and checks the constants referenced by the types and bodies of the local logical declarations. The [recorded inventory](../logs/inventory.log) found zero references to those two helpers and zero local axioms. This diagnostic about the compiled environment plays no part in any theorem.

```bash
lake env lean -o .lake/build/lib/lean/Audit.olean Audit.lean
lake env lean --run scripts/Inventory.lean
```

## Independent finite enumeration

[make_data.py](../scripts/make_data.py) reconstructs the constants by polynomial convolution and long division. For the second symmetric function it uses the two Frobenius orbits of unordered pairs, $\operatorname{Tr}(z^3+z^5)$. Its default mode compares the result byte for byte with `Y64/Data.lean`. The explicit `--write` option regenerates that file.

[independent_check.py](../scripts/independent_check.py) has no imports from the generator. It constructs multiplication by a power table, computes the ten conjugate products separately, and builds 64-bit words in the original position order. It compares each bit with the Lean representation, forms the label matrices and counts all intersections by intersecting neighbor sets. Symmetry is checked before rows are used as columns. It also tests the row pairings, the quadratic coefficients, the two rectangle parities and the histograms of distinct polar forms.

For each witness, $1024^2$ ordered pairs times 16 label pairs give 16,777,216 intersection checks. The [run log](../logs/enumeration.log) reports 33,554,432 in total. The two histograms are a supplemental observation. No histogram is used as a premise of the Lean separation argument. The Python scripts are also independent of the proof build.

## Bibliographic scope

K. Abdukhalikov, E. Bannai and S. Suda, [Association schemes related to universally optimal configurations, Kerdock codes and extremal Euclidean line-sets](https://doi.org/10.1016/j.jcta.2008.07.002), Journal of Combinatorial Theory, Series A **116** (2009), 434–448. The page numbers cited here refer to [arXiv:0802.1425v1](https://arxiv.org/abs/0802.1425v1). The coordinate shortening construction is part of the existing literature. This project checks two specified finite realizations and proves that the resulting colored schemes differ.
