# Public Exposition & Specification Audit — Open Quantum Problem #38 (`OpenQuantumProblem38`)

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)  
**Toolchain:** `leanprover/lean4:v4.36.0` · Stock `Mathlib` `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## 1. Problem Context & Current Landscape

Formulated by Matthias Christandl at the 2012 BIRS workshop *Operator Structures in Quantum Information Theory* (12w5084; [oqp.iqoqi.oeaw.ac.at/the-ppt-squared-conjecture](https://oqp.iqoqi.oeaw.ac.at/the-ppt-squared-conjecture)), **Open Quantum Problem 38** (*The $\mathrm{PPT}^2$ conjecture*) asked whether the composition $\Psi \circ \Phi$ of any two positive-partial-transpose (PPT) completely positive maps is entanglement breaking—or equivalently, in the entanglement-swapping state picture, whether conditioning independent bipartite PPT states $\rho_{AB}$ and $\tau_{CD}$ on any positive measurement operator $M_{BC}$ always yields a separable state on $AD$.

- **High-Dimensional Counterexamples vs. Low-Dimensional & Covariant Positive Regimes:** While OpenAI (2026) disproved the unrestricted conjecture in dimensions $10$ (two maps) and $21$ (trace-preserving channel square), the conjecture **holds** in qubit systems (`PPTCompositionConjecture 2 2 2` and `PPTCompositionConjecture 2 b 2`), in qutrit systems $d = 3$ (Christandl–Müller-Hermes–Wolf 2019, `arXiv:1807.01266`; Chen–Yang–Tang 2019, `arXiv:1807.03636`), and across **all dimensions $d \ge 1$** for broad structured channel families—most notably **Singh & Nechita's (2022, *Annales Henri Poincaré* 23, 3311–3329, `arXiv:2011.03809`)** theorem for all diagonal-unitary covariant (`DUC` / Choi-type) and conjugate diagonal-unitary covariant (`CDUC`) maps (cited on line 47 of `FormalConjectures/OpenQuantumProblems/38.lean`). Unrestricted dimension $d = 4$ (`PPTCompositionConjecture 4 4 4`) remains open.

## 2. Mathematical Proof Architecture

### A. Unified Entanglement-Swapping PPT Preservation & Qubit-Outer Theorems (`OQP38Proofs.lean` & `OQP38PeresHorodecki.lean`)
Using `CStarAlgebra` square-root factorization $M^T = K^H K$ on the middle measurement effect $M \in M_{B \times C}(\mathbb{C})$, `posSemidef_swappedUnnormalized` expresses $\operatorname{swappedUnnormalized}(\rho, \tau, M)$ as $\sum_t S_t^H (\rho \otimes \tau)_{\pi} S_t \succeq 0$ and establishes the exact intertwining identity
$$\big(\operatorname{swappedUnnormalized}(\rho, \tau, M)\big)^\Gamma = \operatorname{swappedUnnormalized}(\rho, \tau^\Gamma, M).$$
Combining this with `swappedUnnormalized_choiMatrix` proves that PPT maps are closed under arbitrary finite-dimensional composition (`isPPTMap_comp`). When the outer systems are qubits ($a = c = 2$, arbitrary intermediate dimension $b \in \mathbb{N}$), applying our self-contained two-qubit Peres–Horodecki theorem (`OQP38PeresHorodecki.inSepCone_of_isPPT2`) immediately yields `ppt_squared_conjecture.variants.two_outer` (`PPTCompositionConjecture 2 b 2`), `dim_two` (`b = 2`), `channel_square_dim_two`, and `swapping_two_outer`.

### B. Elementary Two-Qubit Block Proof of Singh & Nechita (2022) in Arbitrary Dimension $d$ (`OQP38Proofs.singh_nechita_covariant_poly`)
Rather than requiring hypergraph factor-width-two machinery, we give a direct, constructive stock-Mathlib decomposition of $J(\Psi \circ \Phi)$ for any pair of PPT `DUC` maps $\Phi, \Psi : M_I(\mathbb{C}) \to M_I(\mathbb{C})$:
1. **Discrete Phase Selection (`duc_zero_off_support`):** Testing `IsDiagUnitaryCovariant` against $\pm 1$ and $\sqrt{-1}$ diagonal unitaries proves that $\Phi(E_{ii}) = \sum_k A_{ki} E_{kk}$ and $\Phi(E_{ij}) = B_{ij} E_{ij}$ ($i \ne j$).
2. **Pairwise $2 \times 2$ Minor Extraction (`duc_ppt_props`):** Positivity of $J(\Phi)$ and $J(\Phi)^\Gamma$ yields $A_{ki} \ge 0$, $B_{ji} = \overline{B_{ij}}$, $|B_{ij}|^2 \le A_{ii} A_{jj}$ (CP minor), and $|B_{ij}|^2 \le A_{ji} A_{ij}$ for $i \ne j$ (PPT minor).
3. **Subspace Two-Qubit X-State Decomposition:** For the composed map $\Psi \circ \Phi$, every coherence $M_{ij} = B^{(2)}_{ij} B^{(1)}_{ij}$ ($i \ne j$) satisfies *both*:
   - $|M_{ij}|^2 \le \big(A^{(2)}_{ij} A^{(1)}_{ji}\big)\big(A^{(2)}_{ji} A^{(1)}_{ij}\big) = c_{ij} c_{ji}$ (from both PPT minors), and
   - $|M_{ij}|^2 \le \big(A^{(2)}_{ji} A^{(1)}_{ii} + A^{(2)}_{jj} A^{(1)}_{ji}\big)\big(A^{(2)}_{ii} A^{(1)}_{ij} + A^{(2)}_{ij} A^{(1)}_{jj}\big) = d_{ji} d_{ij}$ (from cross-multiplying one CP minor with one PPT minor!).
   Embedding the resulting $4 \times 4$ PPT two-qubit X-state `twoQubitX(c_{ij}, c_{ji}, d_{ji}, d_{ij}, M_{ij})` onto $\operatorname{span}\{|i\rangle, |j\rangle\}^{\otimes 2}$ for each ordered pair $i \ne j$ with weight $\frac{1}{2}$ accounts for all off-diagonal coherences of $J(\Psi \circ \Phi)$ while staying strictly within the diagonal budget $(A^{(2)} A^{(1)})_{ki}$, leaving a nonnegative diagonal remainder `diagRem`. Applying `inSepCone_of_isPPT2` to each two-qubit block and matrix-transpose conjugation $\tau(X) = X^T$ extends the result across all four `{DUC, CDUC} × {DUC, CDUC}` combinations.

### C. Universal All-Dimension CCNR / Realignment $\mathrm{PPT}^2$ Ceiling (`OQP38RealignmentCeiling.lean`)
Using a rectangular-SVD-free variational Schatten-1 trace norm (`traceNorm`), an antisymmetric sum-of-squares PPT purity reduction inequality $\|C\|_F^2 \le \|\operatorname{Tr}_A C\|_F^2$, and spectral `PosDef` geometric-mean middle-system gauge balancing $G P_\varepsilon G = G^{-1} Q_\varepsilon G^{-1}$ as $\varepsilon \downarrow 0$, `OQP38RealignmentCeiling.lean` proves $\|\mathcal{R}(C_{\Psi \circ \Phi})\|_* \le \operatorname{Re}\,\operatorname{Tr}(C_{\Psi \circ \Phi})$ for all $(a, b, c)$.

## 3. Specification Audit (`Challenge.lean`, `Solution.lean`, and Upstream Provenance)

1. **Upstream `FormalConjectures` Provenance (`e67fd72ee1f47cc0f1056536be90f642ba124d55`):** Every upstream definition in `OpenQuantumProblem38`, all twelve upstream API theorems, and `ppt_squared_conjecture.variants.dim_two` match `FormalConjectures/OpenQuantumProblems/38.lean` verbatim.
2. **Scope & Honest Attribution:** Unrestricted `PPTCompositionConjecture 3 3 3` (whose published proofs depend on projective Bézout intersection for rank-4 $3 \times 3$ PPT states), the high-dimensional counterexamples (`dim_ten`, `dim_twenty_one`), and the open general `dim_four` conjecture are clearly distinguished in `formalization.yaml` and `README.md` from the proved low-dimensional, arbitrary-$d$ Singh–Nechita covariant, and universal CCNR theorems formalized here.
3. **Compile-Time & AST Parity (`Audit.lean` & `check_comparator_parity.lean`):** `Challenge.lean` and `Solution.lean` share identical `public import` headers and byte-for-byte declaration skeletons across all twenty `comparator.json` theorems, with transitive axioms restricted to `{propext, Classical.choice, Quot.sound}`.
