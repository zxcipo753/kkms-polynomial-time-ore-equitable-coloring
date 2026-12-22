# KKMS v4.1.0 Quadruple-Kernel Lean 4 Verification Summary

- **Verification UTC**: `2026-12-22T15:29:43Z` – `2026-12-22T15:45:07Z` (`916.35s` end-to-end replay on 8-core / 50 GiB RAM Linux x86_64 VM)
- **Lean Toolchain**: `leanprover/lean4:v4.35.0` (`githash: eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Lake `5.0.0-src+eb6cafb`)
- **Mathlib Pin**: `56a005855ea17e0b0958f73ec801ae140b0a1679` (package name `"kkms"` in `lake-manifest.json`)
- **Source Footprint**: `147` Lean files (`105` `KKMS` + `42` SHA-256-locked inherited `KKOre`), `165,702` lines
- **Source Tree Digest (`source_sha256`)**: `9d7a97bd33a6e6a2792d2ceab911a334920dc1e910fdfa673138440190536e5f`
- **Inherited `KKOre/` Lock Digest**: `1ab4d7ae608eed5d07226bd3b4f4be43ccd630319095e8cc59f860695f44c4a1` (42 files, unchanged)

## Kernel Binary Provenance (`leanprover/lean4:v4.35.0`, x86_64-unknown-linux-gnu)

| Binary | SHA-256 |
|---|---|
| `lean` | `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38` |
| `lake` | `8ba83c98f76562d03b8dbc33f1057151ba6cbb121679dde76b2260ccc90495e1` |
| `leanexport` | `f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074` |
| `leanchecker` | `12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6` |
| `leanchecker-paranoid` | `ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274` |
| `nanoda_bin` | `cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5` |

## Quadruple-Kernel Audit Results (4/4 PASS)

Command executed:
```bash
python3 -u check_lean.py \
  --threads 8 \
  --archive kkms_v41_export.ndjson.gz \
  --json-out verification_logs/lean_audit_report.json \
  --report-out verification_logs/lean_audit_report.txt
```

| Stage / Kernel | Verdict | Details |
|---|---|---|
| **Static Audit** | **PASS** | `147` files, `165,702` lines, `0` forbidden tokens (`0 sorry`, `0 admit`, `0 custom axiom`, `0 native_decide`, `0 sorryAx`, `0 unsafe`, `0 implemented_by`, `0 extern`, `0 partial`, `0 opaque`, `0` linter disables), `45` closed gates in `verified_bundle.{u}` with exact `*_rfl` readbacks, `390` registered targets. |
| **K1: `lake --wfail build KKMS`** | **PASS** | Exit `0` (`0` errors, `0` warnings across all `1,482` build jobs). |
| **`#print axioms` (390/390)** | **PASS** | Every registered target depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`. |
| **Computability + `#eval` (20/20)** | **PASS** | All `20/20` executable solvers pass `Lean.isNoncomputable env decl == false` AND execute concretely via `#eval` (all operational solvers return `memValid = true`; `threeShiftOp` on the 9-vertex 4-regular sharpness graph `tripleSharpGraph` returns `shifts = 3`). |
| **NDJSON Export (`leanexport`)** | **PASS** | `846,763,698` bytes (`15,654,462` lines), `31,678` top-level records (`23,494` thm, `7,559` def, `616` inductive, `4` quot, `3` standard axioms, `2` Mathlib/Init opaque), raw SHA-256 `c6d7539db3229c613196b185da95cf2b12cdbb4a0c66eee070067392c847d6f9`, gzip archive SHA-256 `cd5317d1e435d10a08df2f715e27313edc4a69875adb5cea36c6859a97228885`. |
| **K2: `leanchecker --from-export`** | **PASS** | `Lean default kernel accepts the solution` |
| **K3: `leanchecker-paranoid --from-export`** | **PASS** | `Lean default kernel accepts the solution` |
| **K4: Rust `nanoda_bin`** | **PASS** | `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["Classical.choice", "Quot.sound", "propext"]`, `num_threads: 8` -> `Checked 33048 declarations with no errors` |

## Audit Fixes Closed in `v4.1.0`

- **P0.4 (`Lemma 10.2`)**: `threeShiftSearch_spec` / `threeShiftOp_spec` / `Lemma10_2_ThreeShiftOpStmt` now tie `shifts ≤ 3` to an explicit verified shift sequence `SpecGate.ValidShiftSeq G v f path c` with `path.length = shifts ≤ 3` AND vertex displacement `((Finset.univ.erase v).filter (fun u => c u ≠ f u)).card ≤ shifts`.
- **P1 (`Corollary 1.3`, `Lemma 8.5`, `20/20 #eval`)**:
  - `digraphOp_spec` / `Corollary1_3_DigraphOHS1OpStmt` now verify the full end-move reordering sequence `SpecGate.ValidReorderSeq D moves ord₀ ord` from two-group initialization `ord₀` to terminal ordering `ord` (`moves < 2kn`), terminal backward incidence `≤ D.mu v`, and forward monochromatic arcs.
  - Added exported Spec-Gate `KKMS.SpecGate.Lemma8_5_MoveHoleOpStmt` (`KKMS.MainTheorem.lemma8_5_moveHoleOp` + `_rfl`) for generalized Lemma 8.5 (`moveHoleAnyOp`).
  - Expanded `#eval` coverage in `check_lean.py` from `4/19` to all **`20/20`** computable solvers.
- **P2 (`OpSemantics` hygiene & doc alignment)**:
  - Strengthened `OpSemantics.OpState` with `allocs : List (ℕ × ℕ)` and `memValid : Bool`: `.alloc` rejects `0`-word allocations, `.free` verifies exact LIFO `(tag, words)` match without saturating underflow, `.withArray` skips `words = 0`, `.call` preserves stack frame discipline, and all 15 operational Spec-Gates require `run.memValid = true`.
  - Aligned `Section10.lean` documentation (`2n + 2` steps on `n ≤ r`), added `partial|opaque` to `FORBIDDEN_PATTERN` in `check_lean.py`, and verified zero credential/username/internal-path leaks.
- **Honest Scope Boundary (Eliminating P0.1–P0.3 Overclaiming)**:
  - `OpSemantics.lean`, `SpecGate.lean`, `SpecGateV4.lean`, `MainTheorem.lean`, and `COVERAGE_FINAL.md` explicitly distinguish (i) 100% formally verified computable mathematical correctness + memory-valid structured accounting traces / `CallTree` recurrences in Lean 4 from (ii) imperative adjacency-list word-RAM layout correspondence established analytically in the manuscript text.
