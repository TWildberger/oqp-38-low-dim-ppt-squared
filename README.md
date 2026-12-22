# Open Quantum Problem #38: Low-Dimensional, Diagonal-Unitary Covariant (Singh–Nechita), and Universal CCNR $\mathrm{PPT}^2$ Theorems (`Lean v4.36.0`)

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) of low-dimensional positive cases, **Singh & Nechita's (2022) arbitrary-dimension diagonal-unitary covariant $\mathrm{PPT}^2$ theorem**, and the **universal all-dimension CCNR / realignment separability ceiling** for **Open Quantum Problem 38** (*The PPT-squared conjecture*, [oqp.iqoqi.oeaw.ac.at/the-ppt-squared-conjecture](https://oqp.iqoqi.oeaw.ac.at/the-ppt-squared-conjecture)), aligned verbatim with [`FormalConjectures/OpenQuantumProblems/38.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/OpenQuantumProblems/38.lean).

## Verified Public Theorems (`comparator.json`)

All nineteen upstream definitions in `namespace OpenQuantumProblem38` (`Operator`, `IsDensityMatrix`, `partialTransposeRight`, `IsPPT`, `IsSeparable`, `maximallyEntangledOperator`, `bellState`, `partialTraceMiddle`, `jointState`, `swappedUnnormalized`, `successWeight`, `swappedState`, `PPTSwappingConjecture`, `choiMatrix`, `IsCompletelyPositive`, `IsPPTMap`, `IsEntanglementBreaking`, `PPTCompositionConjecture`, `PPTSquareConjecture`) are copied verbatim from `FormalConjectures/OpenQuantumProblems/38.lean` at `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`. `comparator.json` directly verifies **twenty** public theorems in `Solution.lean` against `Challenge.lean`:

### A. Low-Dimensional & Arbitrary-Middle-Dimension Positive Resolutions
1. **`OpenQuantumProblem38.ppt_squared_conjecture.variants.dim_two`** *(exact verbatim signature from `OpenQuantumProblems/38.lean` line 312)*: `PPTCompositionConjecture 2 2 2`.
2. **`OpenQuantumProblem38.ppt_squared_conjecture.variants.channel_square_dim_two`**: `PPTSquareConjecture 2`.
3. **`OpenQuantumProblem38.ppt_squared_conjecture.variants.two_outer`**: `∀ b : ℕ, PPTCompositionConjecture 2 b 2` (every composition $M_2 \to M_b \to M_2$ of PPT maps through an arbitrary intermediate dimension $b$ is entanglement breaking).
4. **`OpenQuantumProblem38.ppt_squared_conjecture.variants.subqubit`**: `a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1 → PPTCompositionConjecture a b c`.
5. **`OpenQuantumProblem38.ppt_squared_conjecture.variants.swapping_two_outer`**: Positive entanglement-swapping resolution (`IsSeparable (swappedState ρ τ M)`) for qubit outer systems ($a = d = 2$) across arbitrary finite middle dimensions $(b, c)$ and arbitrary positive semidefinite joint effects $M$.

### B. Arbitrary-Dimension Covariant $\mathrm{PPT}^2$ & Universal Realignment Ceiling
6. **`OpenQuantumProblem38.ppt_squared_conjecture.variants.singh_nechita_duc`** *(Singh & Nechita 2022, Annales Henri Poincaré 23, 3311–3329; cited on line 47 of `OpenQuantumProblems/38.lean`)*: For **every finite dimension $d \in \mathbb{N}$** (including $d = 3$ and open dimension $d = 4$), the composition of any two diagonal-unitary covariant (`IsDiagUnitaryCovariant`, encompassing all Choi-type, depolarizing, dephasing, and amplitude-damping maps) PPT maps on $M_d(\mathbb{C})$ is entanglement breaking.
7. **`OpenQuantumProblem38.ppt_squared_conjecture.variants.singh_nechita_covariant`** *(Singh & Nechita 2022, Theorem 5.3)*: Extends `singh_nechita_duc` to all four `{DUC, CDUC} × {DUC, CDUC}` combinations (`IsDiagUnitaryCovariant ∨ IsConjDiagUnitaryCovariant`) in every finite dimension $d \in \mathbb{N}$.
8. **`OpenQuantumProblem38.ppt_squared_conjecture.variants.ccnr_realignment_ceiling`**: For **all finite dimensions $(a, b, c)$** and any pair of PPT linear maps $\Phi : M_a(\mathbb{C}) \to M_b(\mathbb{C})$ and $\Psi : M_b(\mathbb{C}) \to M_c(\mathbb{C})$,
   $$\| \mathcal{R}(C_{\Psi \circ \Phi}) \|_* \le \operatorname{Re}\,\operatorname{Tr}(C_{\Psi \circ \Phi}),$$
   proving that the Computable Cross-Norm / Realignment (CCNR) criterion can never detect entanglement in any composed PPT Choi operator in any dimension.

### C. Twelve Upstream `OpenQuantumProblem38` API & Swapping Theorems
9–20. `partialTransposeRight_involutive`, `isSeparable_kronecker`, `isPPT_of_isSeparable`, `isDensityMatrix_of_isSeparable`, `isDensityMatrix_bellState`, `not_isPPT_bellState`, `successWeight_eq_trace`, `successWeight_nonneg`, `trace_swappedState`, `swappedUnnormalized_apply`, `swappedUnnormalized_product`, and `swappedUnnormalized_choiMatrix` (copied verbatim from `OpenQuantumProblems/38.lean`).

## Supporting Theorems (`OQP38Proofs.lean`, `OQP38PeresHorodecki.lean`, and `OQP38RealignmentCeiling.lean`)

The twenty `comparator.json` targets in `Solution.lean` are backed by three internal proof modules (checked by Lean and `leanchecker --fresh Solution` as transitive dependencies of `Solution.lean`, though not listed directly in `comparator.json`):

- **`OQP38PeresHorodecki.inSepCone_of_isPPT2`** (`OQP38PeresHorodecki.lean`): Self-contained stock-Mathlib proof of the Woronowicz / Peres–Horodecki separability cone theorem on $\mathbb{C}^2 \otimes \mathbb{C}^2$.
- **`OQP38Proofs.singh_nechita_covariant_poly` & `OQP38Proofs.isPPT_swappedUnnormalized`** (`OQP38Proofs.lean`): Polymorphic `[Fintype I] [DecidableEq I]` proof of Singh–Nechita's covariant $\mathrm{PPT}^2$ theorem by decomposing $J(\Psi \circ \Phi)$ into nonnegative product diagonal terms plus $\binom{d}{2}$ embedded two-qubit X-state PPT blocks (each separable by `inSepCone_of_isPPT2`), together with general Choi entanglement-swapping PPT preservation.
- **`OQP38RealignmentCeiling.ccnr_traceNorm_compChoi_le_trace`** (`OQP38RealignmentCeiling.lean`): SVD-free variational trace-norm and spectral `PosDef` geometric-mean balancing proof of the universal all-dimension CCNR $\mathrm{PPT}^2$ ceiling.

## Build & Multi-Kernel Audit

```bash
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
# Linux 6-kernel bubblewrap audit:
lake comparator --paranoid --config comparator.json
```

Local `Challenge.lean` vs. `Solution.lean` declaration-skeleton parity and standard axiom footprint (`[propext, Classical.choice, Quot.sound]`) are checked at compile time by `Audit.lean`.
