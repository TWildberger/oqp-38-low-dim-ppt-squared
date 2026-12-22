/-
Copyright 2026 The Formal Conjectures Authors & Tyler Wildberger.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Open Quantum Problem 38: Low-Dimensional, Diagonal-Unitary Covariant, and CCNR PPT-Squared Theorems (`Challenge.lean`)

Matches `FormalConjectures/OpenQuantumProblems/38.lean` (at `google-deepmind/formal-conjectures`
commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`) verbatim across all upstream operator,
entanglement-swapping, and Choi-map definitions, the twelve upstream API theorems, and
`OpenQuantumProblem38.ppt_squared_conjecture.variants.dim_two : PPTCompositionConjecture 2 2 2`,
and formalizes:
1. Low-dimensional channel-square (`PPTSquareConjecture 2`), arbitrary-middle-dimension qubit-outer
   map composition (`PPTCompositionConjecture 2 b 2`), arbitrary-middle-dimension qubit-outer
   entanglement swapping (`swapping_two_outer`), and sub-qubit composition (`a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1`).
2. **Singh & Nechita (2022, *Annales Henri Poincaré* 23, 3311–3329, `arXiv:2011.03809`, cited in
   `OpenQuantumProblems/38.lean`)**: the $\mathrm{PPT}^2$ conjecture holds in **every finite
   dimension $d$** (including $d = 3$ and open dimension $d = 4$) for all diagonal-unitary covariant
   (`DUC` / Choi-type) and conjugate diagonal-unitary covariant (`CDUC`) PPT maps.
3. **Universal All-Dimension CCNR / Realignment $\mathrm{PPT}^2$ Ceiling**: across **all finite
   dimensions $(a, b, c)$**, $\|\mathcal{R}(C_{\Psi \circ \Phi})\|_* \le \operatorname{Re}\,\operatorname{Tr}(C_{\Psi \circ \Phi})$.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace OpenQuantumProblem38

noncomputable section

variable {A B C D : Type*}

/-- A square matrix in the computational basis of a system indexed by $I$. -/
abbrev Operator (I : Type*) := Matrix I I ℂ

/-- A density matrix is positive semidefinite and has trace one. -/
def IsDensityMatrix [Fintype A] (ρ : Operator A) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Transpose the second tensor factor in its computational basis. -/
def partialTransposeRight (X : Operator (A × B)) : Operator (A × B) :=
  fun i j ↦ X (i.1, j.2) (j.1, i.2)

/-- A bipartite operator and its right partial transpose are both positive semidefinite. -/
def IsPPT (X : Operator (A × B)) : Prop :=
  X.PosSemidef ∧ (partialTransposeRight X).PosSemidef

/-- A separable state is a finite convex combination of product density matrices. -/
def IsSeparable [Fintype A] [Fintype B] (ρ : Operator (A × B)) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (X : Fin k → Operator A) (Y : Fin k → Operator B),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, IsDensityMatrix (X i)) ∧ (∀ i, IsDensityMatrix (Y i)) ∧
    ρ = ∑ i, (p i : ℂ) • (X i ⊗ₖ Y i)

theorem partialTransposeRight_involutive : Function.Involutive (@partialTransposeRight A B) := by
  sorry

theorem isSeparable_kronecker [Fintype A] [Fintype B] {X : Operator A} {Y : Operator B}
    (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y) : IsSeparable (X ⊗ₖ Y) := by
  sorry

theorem isPPT_of_isSeparable [Fintype A] [Fintype B] {ρ : Operator (A × B)}
    (h : IsSeparable ρ) : IsPPT ρ := by
  sorry

theorem isDensityMatrix_of_isSeparable [Fintype A] [Fintype B] {ρ : Operator (A × B)}
    (h : IsSeparable ρ) : IsDensityMatrix ρ := by
  sorry

/-- The operator $|\Omega\rangle\langle\Omega|$ for $|\Omega\rangle=\sum_i |ii\rangle$. -/
def maximallyEntangledOperator (B : Type*) [DecidableEq B] : Operator (B × B) :=
  let v : B × B → ℂ := fun i ↦ if i.1 = i.2 then 1 else 0
  vecMulVec v (star v)

/-- The normalized projector onto $(|00\rangle+|11\rangle)/\sqrt 2$. -/
def bellState : Operator (Fin 2 × Fin 2) :=
  (2 : ℂ)⁻¹ • maximallyEntangledOperator (Fin 2)

theorem isDensityMatrix_bellState : IsDensityMatrix bellState := by
  sorry

/-- The antisymmetric vector $|01\rangle-|10\rangle$ detects the negative partial transpose. -/
theorem not_isPPT_bellState : ¬ IsPPT bellState := by
  sorry

section Swapping

variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- The partial trace over $BC$ in the ordering $(AD)(BC)$. -/
def partialTraceMiddle (X : Operator ((A × D) × (B × C))) : Operator (A × D) :=
  fun i j ↦ ∑ t, X (i, t) (j, t)

/-- Write $\rho_{AB}\otimes\tau_{CD}$ in the order $(AD)(BC)$. -/
def jointState (ρ : Operator (A × B)) (τ : Operator (C × D)) : Operator ((A × D) × (B × C)) :=
  let f := fun (i : (A × D) × (B × C)) ↦ ((i.1.1, i.2.1), (i.2.2, i.1.2))
  (ρ ⊗ₖ τ).submatrix f f

variable [DecidableEq A] [DecidableEq D]

/-- The unnormalized output $\operatorname{Tr}_{BC}[(\rho_{AB}\otimes\tau_{CD})
(I_A\otimes M_{BC}\otimes I_D)]$. -/
def swappedUnnormalized (ρ : Operator (A × B)) (τ : Operator (C × D)) (M : Operator (B × C)) :
    Operator (A × D) :=
  partialTraceMiddle (jointState ρ τ * ((1 : Operator (A × D)) ⊗ₖ M))

/-- The outcome weight. For a measurement effect $0\leq M\leq I$ this is a probability.
Scaling a positive $M$ to an effect does not change the normalized output. -/
def successWeight (ρ : Operator (A × B)) (τ : Operator (C × D)) (M : Operator (B × C)) : ℂ :=
  (swappedUnnormalized ρ τ M).trace

/-- Condition on the middle measurement outcome when its weight is nonzero. -/
def swappedState (ρ : Operator (A × B)) (τ : Operator (C × D)) (M : Operator (B × C)) :
    Operator (A × D) :=
  (successWeight ρ τ M)⁻¹ • swappedUnnormalized ρ τ M

variable (ρ : Operator (A × B)) (τ : Operator (C × D)) (M : Operator (B × C))

theorem successWeight_eq_trace : successWeight ρ τ M =
    (jointState ρ τ * ((1 : Operator (A × D)) ⊗ₖ M)).trace := by
  sorry

/-- The complex trace defining the success weight is real and nonnegative. -/
theorem successWeight_nonneg (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ (successWeight ρ τ M).re ∧ (successWeight ρ τ M).im = 0 := by
  sorry

theorem trace_swappedState (hp : successWeight ρ τ M ≠ 0) : (swappedState ρ τ M).trace = 1 := by
  sorry

/-- Contract both middle row indices against the corresponding column indices of $M$. -/
theorem swappedUnnormalized_apply (i j : A × D) :
    swappedUnnormalized ρ τ M i j =
      ∑ x : B × C, ∑ y : B × C, ρ (i.1, x.1) (j.1, y.1) * τ (x.2, i.2) (y.2, j.2) * M y x := by
  sorry

/-- Product inputs leave the outside systems in their product, weighted by the middle outcome. -/
theorem swappedUnnormalized_product (X : Operator A) (Y : Operator B) (Z : Operator C)
    (W : Operator D) : swappedUnnormalized (X ⊗ₖ Y) (Z ⊗ₖ W) M =
      ((Y ⊗ₖ Z) * M).trace • (X ⊗ₖ W) := by
  sorry

end Swapping

/-- The original state assertion for all finite local dimensions. -/
def PPTSwappingConjecture : Prop :=
  ∀ (a b c d : ℕ) (ρ : Operator (Fin a × Fin b)) (τ : Operator (Fin c × Fin d))
    (M : Operator (Fin b × Fin c)), IsDensityMatrix ρ → IsPPT ρ → IsDensityMatrix τ →
    IsPPT τ → M.PosSemidef → successWeight ρ τ M ≠ 0 → IsSeparable (swappedState ρ τ M)

/-- In the input-output convention, the $(i,j)$ block of the Choi matrix is $\Phi(E_{ij})$. -/
def choiMatrix [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Operator (A × B) :=
  fun i j ↦ Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- A maximally entangled measurement on the shared systems contracts two Choi matrices to the
Choi matrix of the composition, with the first map applied first. -/
theorem swappedUnnormalized_choiMatrix [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (Φ : Operator A →ₗ[ℂ] Operator B) (Ψ : Operator B →ₗ[ℂ] Operator C) :
    swappedUnnormalized (choiMatrix Φ) (choiMatrix Ψ) (maximallyEntangledOperator B) =
      choiMatrix (Ψ.comp Φ) := by
  sorry

/-- Choi's criterion for complete positivity. -/
def IsCompletelyPositive [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- A completely positive map whose composition with output transposition is completely positive. -/
def IsPPTMap [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  IsCompletelyPositive Φ ∧ (partialTransposeRight (choiMatrix Φ)).PosSemidef

/-- A map is entanglement breaking if its Choi matrix is in the separable cone. Nonnegative
coefficients can be absorbed into either positive factor. The empty sum covers the zero map. -/
def IsEntanglementBreaking [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  ∃ (k : ℕ) (X : Fin k → Operator A) (Y : Fin k → Operator B),
    (∀ i, (X i).PosSemidef) ∧ (∀ i, (Y i).PosSemidef) ∧ choiMatrix Φ = ∑ i, X i ⊗ₖ Y i

/-- The two-map assertion for a composition through dimensions $a,b,c$. -/
def PPTCompositionConjecture (a b c : ℕ) : Prop :=
  ∀ (Φ : Operator (Fin a) →ₗ[ℂ] Operator (Fin b)) (Ψ : Operator (Fin b) →ₗ[ℂ] Operator (Fin c)),
    IsPPTMap Φ → IsPPTMap Ψ → IsEntanglementBreaking (Ψ.comp Φ)

/-- The channel square assertion on $M_d(\mathbb C)$. -/
def PPTSquareConjecture (d : ℕ) : Prop :=
  ∀ Φ : Operator (Fin d) →ₗ[ℂ] Operator (Fin d),
    IsPPTMap Φ → (∀ X, (Φ X).trace = X.trace) → IsEntanglementBreaking (Φ.comp Φ)

/-- A linear map on $M_A(\mathbb C)$ is diagonal-unitary covariant (DUC) if it commutes with
conjugation by every diagonal unitary matrix `diagonal u` (`∀ i, star (u i) * u i = 1`). This class
encompasses all Choi-type maps, depolarizing maps, dephasing/Schur-multiplier maps, and
amplitude-damping channels (Singh–Nechita 2022). -/
def IsDiagUnitaryCovariant [Fintype A] [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator A) : Prop :=
  ∀ u : A → ℂ, (∀ i, star (u i) * u i = 1) → ∀ X : Operator A,
    Φ (diagonal u * X * star (diagonal u)) = diagonal u * Φ X * star (diagonal u)

/-- A linear map on $M_A(\mathbb C)$ is conjugate diagonal-unitary covariant (CDUC) if
$\Phi(U X U^\dagger) = U^\dagger \Phi(X) U$ for every diagonal unitary $U = \operatorname{diag}(u)$. -/
def IsConjDiagUnitaryCovariant [Fintype A] [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator A) : Prop :=
  ∀ u : A → ℂ, (∀ i, star (u i) * u i = 1) → ∀ X : Operator A,
    Φ (diagonal u * X * star (diagonal u)) = star (diagonal u) * Φ X * diagonal u

/-- Realignment (reshuffling) map $\mathcal{R} : M_{A \times B} \to M_{A^2, B^2}$ sending
$M_{(a_1, b_1), (a_2, b_2)}$ to $\mathcal{R}(M)_{(a_1, a_2), (b_1, b_2)}$. -/
def realign (M : Matrix (A × B) (A × B) ℂ) : Matrix (A × A) (B × B) ℂ :=
  fun x y ↦ M (x.1, y.1) (x.2, y.2)

/-- Squared Euclidean $\ell^2$ norm of a complex vector. -/
def vecNormSq {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i : I, Complex.normSq (v i)

/-- Standard Euclidean $\ell^2 \to \ell^2$ operator contraction ($\|U\|_{2 \to 2} \le 1$). -/
def IsOpContraction {I J : Type*} [Fintype I] [Fintype J] (U : Matrix I J ℂ) : Prop :=
  ∀ v : J → ℂ, vecNormSq (U.mulVec v) ≤ vecNormSq v

/-- Variational candidate set $\{ \operatorname{Re}\operatorname{Tr}(U^H M) \mid \|U\|_{2\to 2} \le 1 \}$. -/
def traceNormSet {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) : Set ℝ :=
  { r : ℝ | ∃ U : Matrix I J ℂ, IsOpContraction U ∧ r = Complex.re (Matrix.trace (Uᴴ * M)) }

/-- Variational Schatten-1 / nuclear trace norm
$\|M\|_* := \sup_{\|U\|_{2 \to 2} \le 1} \operatorname{Re}\operatorname{Tr}(U^H M)$. -/
def traceNorm {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) : ℝ :=
  sSup (traceNormSet M)

/-- The composition of two qubit PPT maps is entanglement breaking by the
Peres–Horodecki separability criterion on $\mathbb C^2\otimes\mathbb C^2$. -/
theorem ppt_squared_conjecture.variants.dim_two : PPTCompositionConjecture 2 2 2 := by
  sorry

/-- Every trace-preserving qubit PPT channel has an entanglement-breaking square. -/
theorem ppt_squared_conjecture.variants.channel_square_dim_two : PPTSquareConjecture 2 := by
  sorry

/-- For **every** intermediate system dimension $b \in \mathbb N$, the composition of any two PPT
maps $\Phi : M_2(\mathbb C) \to M_b(\mathbb C)$ and $\Psi : M_b(\mathbb C) \to M_2(\mathbb C)$
is entanglement breaking. -/
theorem ppt_squared_conjecture.variants.two_outer (b : ℕ) :
    PPTCompositionConjecture 2 b 2 := by
  sorry

/-- Whenever at least one of the three dimensions $(a, b, c)$ is at most $1$ (empty or classical
one-dimensional wire), every composition of PPT maps through $(a, b, c)$ is entanglement breaking. -/
theorem ppt_squared_conjecture.variants.subqubit {a b c : ℕ} (h : a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1) :
    PPTCompositionConjecture a b c := by
  sorry

/-- Positive resolution of `PPTSwappingConjecture` for qubit outer systems (`a = d = 2`) across
**arbitrary** finite middle dimensions `b, c : ℕ`: conditioning two PPT states
$\rho \in M_2 \otimes M_b$ and $\tau \in M_c \otimes M_2$ on any positive semidefinite joint
measurement $M \in M_b \otimes M_c$ of nonzero weight yields a separable two-qubit state. -/
theorem ppt_squared_conjecture.variants.swapping_two_outer (b c : ℕ)
    (ρ : Operator (Fin 2 × Fin b)) (τ : Operator (Fin c × Fin 2))
    (M : Operator (Fin b × Fin c)) :
    IsDensityMatrix ρ → IsPPT ρ → IsDensityMatrix τ → IsPPT τ →
    M.PosSemidef → successWeight ρ τ M ≠ 0 → IsSeparable (swappedState ρ τ M) := by
  sorry

/-- **Singh & Nechita (2022, *Annales Henri Poincaré* 23, 3311–3329, `arXiv:2011.03809`):**
In **every finite dimension $d \in \mathbb N$** (including $d = 3$ and the open dimension $d = 4$),
the composition of any two diagonal-unitary covariant (Choi-type) PPT linear maps on
$M_d(\mathbb C)$ is entanglement breaking. -/
theorem ppt_squared_conjecture.variants.singh_nechita_duc (d : ℕ)
    (Φ Ψ : Operator (Fin d) →ₗ[ℂ] Operator (Fin d))
    (hΦ_duc : IsDiagUnitaryCovariant Φ) (hΨ_duc : IsDiagUnitaryCovariant Ψ)
    (hΦ : IsPPTMap Φ) (hΨ : IsPPTMap Ψ) :
    IsEntanglementBreaking (Ψ.comp Φ) := by
  sorry

/-- **Singh & Nechita (2022, Theorem 5.3, full `{DUC, CDUC} × {DUC, CDUC}` theorem):**
In **every finite dimension $d \in \mathbb N$**, composing any pair of PPT maps on $M_d(\mathbb C)$
each belonging to either the diagonal-unitary covariant (`DUC`) or conjugate diagonal-unitary
covariant (`CDUC`) family produces an entanglement-breaking map. -/
theorem ppt_squared_conjecture.variants.singh_nechita_covariant (d : ℕ)
    (Φ Ψ : Operator (Fin d) →ₗ[ℂ] Operator (Fin d))
    (hΦ_cov : IsDiagUnitaryCovariant Φ ∨ IsConjDiagUnitaryCovariant Φ)
    (hΨ_cov : IsDiagUnitaryCovariant Ψ ∨ IsConjDiagUnitaryCovariant Ψ)
    (hΦ : IsPPTMap Φ) (hΨ : IsPPTMap Ψ) :
    IsEntanglementBreaking (Ψ.comp Φ) := by
  sorry

/-- **Universal All-Dimension CCNR / Realignment $\mathrm{PPT}^2$ Separability Ceiling:**
For **all finite dimensions $(a, b, c)$** and any pair of PPT linear maps
$\Phi : M_a(\mathbb C) \to M_b(\mathbb C)$ and $\Psi : M_b(\mathbb C) \to M_c(\mathbb C)$, the
composed Choi matrix obeys the Computable Cross-Norm / Realignment (CCNR) separability bound
$\|\mathcal{R}(C_{\Psi \circ \Phi})\|_* \le \operatorname{Re}\,\operatorname{Tr}(C_{\Psi \circ \Phi})$. -/
theorem ppt_squared_conjecture.variants.ccnr_realignment_ceiling (a b c : ℕ)
    (Φ : Operator (Fin a) →ₗ[ℂ] Operator (Fin b))
    (Ψ : Operator (Fin b) →ₗ[ℂ] Operator (Fin c))
    (hΦ : IsPPTMap Φ) (hΨ : IsPPTMap Ψ) :
    traceNorm (realign (choiMatrix (Ψ.comp Φ))) ≤ (choiMatrix (Ψ.comp Φ)).trace.re := by
  sorry

end

end OpenQuantumProblem38
