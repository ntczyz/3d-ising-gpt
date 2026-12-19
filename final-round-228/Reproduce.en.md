# Reproducing the final round

[简体中文](Reproduce.md) · **English**　|　[Findings](README.en.md) · [Derivation and assumptions](Derivation.en.md) · [Numerical checks](Numerics.en.md) · **Reproduction**

This directory audits the [18 December 2026 manuscript by Li et al.](https://github.com/DavetheSlayer/3d-ising-formalization-evidence/blob/7684b6cec54a9375f7e52d24d1ed847e0a1ce588/Ising-Galois.pdf). You can download it separately. Checking the main theorem requires no PDF, original Lean file from the authors, Monte Carlo data or files from earlier rounds. Retain the `modules/` directory and the original bytes. Git line-ending conversion is disabled in the repository.

## 1. Check the files

Start in the repository root or the directory where you extracted the archive. Skip the first line if you are already in `final-round-228/`. The offline check and Lean launcher require Python 3.9 or later. Use Python 3.10 or later to run all numerical scripts.

```sh
cd final-round-228
python -B -X utf8 Run228.py --files-only
```

[Run228.py](Run228.py) verifies the files in [SHA256SUMS](SHA256SUMS), the pinned digests and imports of both combined files, the sources and dependency records for 47 modules, and agreement of the archived axiom reports. This offline mode does not run Lean. Checksums establish consistency within a version. Use the Git commit to identify the source version.

## 2. Read the statements and hypotheses

1. In [IsingPressure.lean](IsingPressure.lean), search for `def cubicZ`, `def entry`, `def item` and `theorem exactSolution`. The theorem's full parameters are `(K h : ℝ) (hk : 0 ≤ K)`. It proves the thermodynamic limit on periodic cubes, absolute convergence and a one-sided error bound for every positive truncation order. Lean starts at `j = 0`, corresponding to `n = j + 1` in the formula.
2. In [IsingCritical.lean](IsingCritical.lean), search for `pressureDerivative`, `zeroFieldLimit`, `magnetBound`, `fieldFloor` and `criticalRecovery`. The last explicitly requires `0 < Kc`, `sharp Kc` and `regularBelow Kc`. See the [end of the log](IsingCritical.log) for the definitions and the [derivation](Derivation.en.md) for the physical inputs.
3. The [pressure transcript](IsingPressure.log) contains 120 lines of `depends on axioms`. The [combined transcript](IsingCritical.log) includes these 120 and adds 40. The 160 reports refer to 159 distinct declarations because `Yang192.unit` is checked twice. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. Check physical hypotheses separately. These counts do not measure the number of theorems in the manuscript.

## 3. Recompile the proofs

The local [lean-toolchain](lean-toolchain) pins Lean 4.8.0. The [lakefile.lean](lakefile.lean) pins this [Mathlib v4.8.0 commit](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac). Install a Lean toolchain manager, Git and Python. Run the following in this directory. Fetching dependencies initially requires network access. The last two commands check the two source layouts. Either may be run separately.

```sh
lake update
lake exe cache get
lake env python -B -X utf8 Run228.py
lake env python -B -X utf8 Run228.py --modules
```

- The default mode compiles the pressure file containing 36 modules. It then uses the resulting module to compile the critical-temperature extension with the remaining 11. For the pressure alone, run `lake env lean -j 1 -s 4096 IsingPressure.lean` here once dependencies are available.
- `--modules` compiles the [43 targets of this round and four dependencies from round 192](modules/) separately, in the order recorded in [Checked228.json](modules/Checked228.json). See the [module transcript](modules/Verified228.log). Both layouts contain the same proofs.
- The launcher writes build products to a temporary directory and checks exit status, diagnostics and axiom lists by declaration. The last line on success is `PASS. All 160 axiom reports match the archive.` In an existing Mathlib 4.8.0 project, you can also run `lake env python -B -X utf8 /path/to/final-round-228/Run228.py`.

We used local Lean 4.8.0 and a configured Mathlib cache for the replays. We also compared 4,326 source files under `Mathlib/` against the official Git blobs after normalizing line endings. All matched. See [Provenance228.json](Provenance228.json). This source comparison does not independently authenticate the cached binaries. We did not repeat a clean online installation.

## 4. Finite computations and numerical checks

Run these in the same directory. Leave assertions enabled by avoiding `-O` and `PYTHONOPTIMIZE`. The first three programs use the standard library. `Boxes228.py` uses `int.bit_count`, introduced in Python 3.10. The specific heat calculation also requires `mpmath`. We used Python 3.11.7 and `mpmath` 1.3.0. The latter can be installed with `python -m pip install mpmath==1.3.0`.

```sh
python -B -X utf8 Boxes228.py 12
python -B -X utf8 Check228.py
python -B -X utf8 Trace228.py
python -B -X utf8 Heat228.py
```

The first line prints the regenerated JSON to the terminal. To compare it automatically to [BoxResult228.json](BoxResult228.json) without overwriting the archive, replace the first command with this one.

```sh
python -B -X utf8 -c "import json, pathlib, Boxes228 as b; assert b.solve(12) == json.loads(pathlib.Path('BoxResult228.json').read_bytes()); print('OK')"
```

[Check228.py](Check228.py) and [Trace228.py](Trace228.py) read the archived JSON. In a standalone download, the first script skips one optional check against earlier connected-support data. In the full repository, `proof196/Cubic196.json` and `proof225/Series225.py` enable the comparison through order eight. [Heat228.py](Heat228.py) reconstructs the central specific heat curve using parameters from Table 2. See the [numerical checks](Numerics.en.md) for the scope of these inputs and results.

[Coefficients and critical roots](Check228.log) · [Trace and norms](Trace228.log) · [Specific heat](Heat228.log) · [Findings](README.en.md)
