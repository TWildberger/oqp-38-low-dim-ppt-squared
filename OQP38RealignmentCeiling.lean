/-
Copyright 2026 Tyler Wildberger.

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
# Universal All-Dimension $\mathrm{PPT}^2$ CCNR Realignment Ceiling (`OQP38RealignmentCeiling.lean`)

Proves in stock-Mathlib Lean `v4.36.0` (with zero rectangular SVD, zero `sorry`, zero
`native_decide`, and strictly standard axioms `{propext, Classical.choice, Quot.sound}`) that for
**arbitrary finite index types** `A`, `B`, `C` and any pair of bipartite PPT operators
`C_Phi : Matrix (A × B) (A × B) ℂ` and `C_Psi : Matrix (B × C) (B × C) ℂ`, the composed Choi
operator `compChoi C_Phi C_Psi : Matrix (A × C) (A × C) ℂ` obeys the **Computable Cross-Norm /
Realignment (CCNR) separability ceiling**:

$$\| \mathcal{R}(C_{\Psi \circ \Phi}) \|_* \le \operatorname{Re}\,\operatorname{Tr}(C_{\Psi \circ \Phi}),$$

and hence for every trace-positive composition,

$$\frac{\| \mathcal{R}(C_{\Psi \circ \Phi}) \|_*}{\operatorname{Re}\,\operatorname{Tr}(C_{\Psi \circ \Phi})} \le 1.$$

All Choi, partial-transpose, and PPT map conventions align verbatim with
`OpenQuantumProblem38` (`FormalConjectures/OpenQuantumProblems/38.lean`).
-/

@[expose] public section

open Matrix Unitary
open scoped Kronecker ComplexOrder MatrixOrder

namespace OQP38RealignmentCeiling

noncomputable section

/-! ## Section 1: Bipartite Operators, Choi Composition, Realignment & Partial Traces -/

/-- A square matrix in the computational basis of a system indexed by $I$. -/
abbrev Operator (I : Type*) := Matrix I I ℂ

/-- Transpose the second tensor factor in its computational basis. -/
def partialTransposeRight {A B : Type*} (X : Operator (A × B)) : Operator (A × B) :=
  fun i j ↦ X (i.1, j.2) (j.1, i.2)

/-- A bipartite operator and its right partial transpose are both positive semidefinite. -/
def IsPPT {A B : Type*} (X : Operator (A × B)) : Prop :=
  X.PosSemidef ∧ (partialTransposeRight X).PosSemidef

/-- Realignment (reshuffling) map $\mathcal{R} : M_{X \times Y} \to M_{X^2, Y^2}$ sending
$M_{(x_1, y_1), (x_2, y_2)}$ to $\mathcal{R}(M)_{(x_1, x_2), (y_1, y_2)}$. -/
def realign {X Y : Type*} (M : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × X) (Y × Y) ℂ :=
  fun x y ↦ M (x.1, y.1) (x.2, y.2)

/-- Composition of bipartite Choi matrices across a shared finite middle system $B$. -/
def compChoi {A B C : Type*} [Fintype B]
    (C_Phi : Matrix (A × B) (A × B) ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) :
    Matrix (A × C) (A × C) ℂ :=
  fun i j ↦ ∑ b₁ : B, ∑ b₂ : B, C_Phi (i.1, b₁) (j.1, b₂) * C_Psi (b₁, i.2) (b₂, j.2)

/-- Partial trace $\operatorname{Tr}_X : M_{X \times Y} \to M_Y$ over the left tensor factor. -/
def partialTraceLeft {X Y : Type*} [Fintype X] (M : Matrix (X × Y) (X × Y) ℂ) : Matrix Y Y ℂ :=
  fun y₁ y₂ ↦ ∑ x : X, M (x, y₁) (x, y₂)

/-- Partial trace $\operatorname{Tr}_Y : M_{X \times Y} \to M_X$ over the right tensor factor. -/
def partialTraceRight {X Y : Type*} [Fintype Y] (M : Matrix (X × Y) (X × Y) ℂ) : Matrix X X ℂ :=
  fun x₁ x₂ ↦ ∑ y : Y, M (x₁, y) (x₂, y)

/-- In the input-output convention of `OpenQuantumProblem38`, the $(i, j)$ block of the Choi
matrix is $\Phi(E_{ij})$. -/
def choiMatrix {A B : Type*} [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) :
    Operator (A × B) :=
  fun i j ↦ Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- Choi's criterion for complete positivity. -/
def IsCompletelyPositive {A B : Type*} [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- A completely positive map whose composition with output transposition is completely positive. -/
def IsPPTMap {A B : Type*} [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  IsCompletelyPositive Φ ∧ (partialTransposeRight (choiMatrix Φ)).PosSemidef

theorem isPPTMap_iff_isPPT_choiMatrix {A B : Type*} [DecidableEq A]
    (Φ : Operator A →ₗ[ℂ] Operator B) :
    IsPPTMap Φ ↔ IsPPT (choiMatrix Φ) :=
  Iff.rfl

/-- Realignment factorizes Choi composition into matrix multiplication:
$\mathcal{R}(C_{\Psi \circ \Phi}) = \mathcal{R}(C_\Phi)\, \mathcal{R}(C_\Psi)$. -/
theorem realign_compChoi {A B C : Type*} [Fintype B]
    (C_Phi : Matrix (A × B) (A × B) ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) :
    realign (compChoi C_Phi C_Psi) = realign C_Phi * realign C_Psi := by
  ext ⟨a₁, a₂⟩ ⟨c₁, c₂⟩
  simp [realign, compChoi, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The trace of a composed Choi matrix equals the middle-system pairing
$\operatorname{Tr}(\operatorname{Tr}_A(C_\Phi) \cdot (\operatorname{Tr}_C C_\Psi)^T)$. -/
theorem trace_compChoi {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (C_Phi : Matrix (A × B) (A × B) ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) :
    Matrix.trace (compChoi C_Phi C_Psi) =
      Matrix.trace (partialTraceLeft C_Phi * (partialTraceRight C_Psi).transpose) := by
  calc
    Matrix.trace (compChoi C_Phi C_Psi)
        = ∑ a : A, ∑ c : C, ∑ b₁ : B, ∑ b₂ : B, C_Phi (a, b₁) (a, b₂) * C_Psi (b₁, c) (b₂, c) := by
            simp [Matrix.trace, Matrix.diag, compChoi, Fintype.sum_prod_type]
    _ = ∑ a : A, ∑ b₁ : B, ∑ c : C, ∑ b₂ : B, C_Phi (a, b₁) (a, b₂) * C_Psi (b₁, c) (b₂, c) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ b₁ : B, ∑ a : A, ∑ c : C, ∑ b₂ : B, C_Phi (a, b₁) (a, b₂) * C_Psi (b₁, c) (b₂, c) :=
          Finset.sum_comm
    _ = ∑ b₁ : B, ∑ a : A, ∑ b₂ : B, ∑ c : C, C_Phi (a, b₁) (a, b₂) * C_Psi (b₁, c) (b₂, c) :=
          Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ b₁ : B, ∑ b₂ : B, ∑ a : A, ∑ c : C, C_Phi (a, b₁) (a, b₂) * C_Psi (b₁, c) (b₂, c) :=
          Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
    _ = Matrix.trace (partialTraceLeft C_Phi * (partialTraceRight C_Psi).transpose) := by
          simp only [Matrix.trace, Matrix.diag, partialTraceLeft, partialTraceRight,
            Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          simp only [Finset.mul_sum]

/-- Real-part form of `trace_compChoi`. -/
theorem re_trace_compChoi {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (C_Phi : Matrix (A × B) (A × B) ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) :
    Complex.re (Matrix.trace (compChoi C_Phi C_Psi)) =
      Complex.re (Matrix.trace (partialTraceLeft C_Phi * (partialTraceRight C_Psi).transpose)) :=
  congrArg Complex.re (trace_compChoi C_Phi C_Psi)

/-- `compChoi` matches the Choi matrix of linear map composition $\Psi \circ \Phi$. -/
theorem choiMatrix_comp_eq_compChoi {A B C : Type*} [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (Φ : Operator A →ₗ[ℂ] Operator B) (Ψ : Operator B →ₗ[ℂ] Operator C) :
    choiMatrix (Ψ.comp Φ) = compChoi (choiMatrix Φ) (choiMatrix Ψ) := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  let X := Φ (Matrix.single a₁ a₂ 1)
  have hX : X = ∑ b₁ : B, ∑ b₂ : B, X b₁ b₂ • Matrix.single b₁ b₂ (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single X
  simp only [choiMatrix, LinearMap.comp_apply, compChoi]
  change Ψ X c₁ c₂ = ∑ b₁ : B, ∑ b₂ : B, X b₁ b₂ * Ψ (Matrix.single b₁ b₂ 1) c₁ c₂
  conv_lhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Partial trace over the left factor preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceLeft {X Y : Type*} [Fintype X] [Fintype Y]
    {C : Matrix (X × Y) (X × Y) ℂ} (hC : C.PosSemidef) :
    (partialTraceLeft C).PosSemidef := by
  have hEq : partialTraceLeft C =
      ∑ x : X, C.submatrix (fun y : Y ↦ (x, y)) (fun y : Y ↦ (x, y)) := by
    ext y₁ y₂
    simp [partialTraceLeft, Matrix.sum_apply]
  rw [hEq]
  exact posSemidef_sum _ fun x _ ↦ hC.submatrix _

/-- Partial trace over the right factor preserves positive semidefiniteness. -/
theorem posSemidef_partialTraceRight {X Y : Type*} [Fintype X] [Fintype Y]
    {C : Matrix (X × Y) (X × Y) ℂ} (hC : C.PosSemidef) :
    (partialTraceRight C).PosSemidef := by
  have hEq : partialTraceRight C =
      ∑ y : Y, C.submatrix (fun x : X ↦ (x, y)) (fun x : X ↦ (x, y)) := by
    ext x₁ x₂
    simp [partialTraceRight, Matrix.sum_apply]
  rw [hEq]
  exact posSemidef_sum _ fun y _ ↦ hC.submatrix _

/-! ## Section 2: Frobenius Norm, $\ell^2$ Operator Contractions & SVD-Free Variational Trace Norm -/

/-- Squared Euclidean $\ell^2$ norm of a complex vector. -/
def vecNormSq {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i : I, Complex.normSq (v i)

/-- Squared Frobenius (Hilbert–Schmidt) norm of a rectangular complex matrix. -/
def frobNormSq {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) : ℝ :=
  ∑ i : I, ∑ j : J, Complex.normSq (M i j)

/-- Frobenius norm $\|M\|_F = \sqrt{\|M\|_F^2}$. -/
def frobNorm {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) : ℝ :=
  Real.sqrt (frobNormSq M)

/-- Standard Euclidean $\ell^2 \to \ell^2$ operator contraction ($\|U\|_{2 \to 2} \le 1$). -/
def IsOpContraction {I J : Type*} [Fintype I] [Fintype J] (U : Matrix I J ℂ) : Prop :=
  ∀ v : J → ℂ, vecNormSq (U.mulVec v) ≤ vecNormSq v

/-- Variational candidate set $\{ \operatorname{Re}\operatorname{Tr}(U^H M) \mid \|U\|_{2\to 2} \le 1 \}$. -/
def traceNormSet {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) : Set ℝ :=
  { r : ℝ | ∃ U : Matrix I J ℂ, IsOpContraction U ∧ r = Complex.re (Matrix.trace (Uᴴ * M)) }

/-- SVD-free variational trace norm (Schatten-1 / nuclear norm)
$\|M\|_* := \sup_{\|U\|_{2 \to 2} \le 1} \operatorname{Re}\operatorname{Tr}(U^H M)$. -/
def traceNorm {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) : ℝ :=
  sSup (traceNormSet M)

theorem vecNormSq_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem frobNormSq_nonneg {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem frobNorm_nonneg {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

theorem frobNorm_mul_self {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    frobNorm M * frobNorm M = frobNormSq M :=
  Real.mul_self_sqrt (frobNormSq_nonneg M)

theorem frobNormSq_conjTranspose {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    frobNormSq Mᴴ = frobNormSq M := by
  simp only [frobNormSq, conjTranspose_apply, RCLike.star_def, Complex.normSq_conj]
  exact Finset.sum_comm

theorem frobNormSq_transpose {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    frobNormSq Mᵀ = frobNormSq M := by
  simp only [frobNormSq, transpose_apply]
  exact Finset.sum_comm

theorem frobNorm_transpose {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    frobNorm Mᵀ = frobNorm M := by
  simp [frobNorm, frobNormSq_transpose]

/-- Realignment is a Frobenius isometry: $\|\mathcal{R}(M)\|_F^2 = \|M\|_F^2$. -/
theorem frobNormSq_realign {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix (X × Y) (X × Y) ℂ) :
    frobNormSq (realign M) = frobNormSq M := by
  simp only [frobNormSq, realign, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  exact Finset.sum_comm

theorem frobNorm_realign {X Y : Type*} [Fintype X] [Fintype Y]
    (M : Matrix (X × Y) (X × Y) ℂ) :
    frobNorm (realign M) = frobNorm M := by
  simp [frobNorm, frobNormSq_realign]

theorem re_star_mul_self (z : ℂ) : Complex.re (star z * z) = Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re]

theorem re_trace_conjTranspose_mul_self {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) :
    Complex.re (Matrix.trace (Mᴴ * M)) = frobNormSq M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
    re_star_mul_self, frobNormSq]
  exact Finset.sum_comm

theorem re_trace_mul_self_of_isHermitian {I : Type*} [Fintype I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian) :
    Complex.re (Matrix.trace (M * M)) = frobNormSq M := by
  have hEq : M * M = Mᴴ * M := by rw [hM.eq]
  rw [hEq, re_trace_conjTranspose_mul_self]

/-- Elementary finite-sum real Cauchy–Schwarz inequality proved via discriminant sum of squares. -/
theorem real_sum_mul_le_sqrt_mul_sqrt {α : Type*} [Fintype α] (f g : α → ℝ) :
    ∑ a : α, f a * g a ≤ Real.sqrt (∑ a : α, f a ^ 2) * Real.sqrt (∑ a : α, g a ^ 2) := by
  let Sf : ℝ := ∑ a : α, f a ^ 2
  let Sg : ℝ := ∑ a : α, g a ^ 2
  let Sfg : ℝ := ∑ a : α, f a * g a
  have hSf_nonneg : 0 ≤ Sf := Finset.sum_nonneg fun a _ ↦ sq_nonneg (f a)
  have hSg_nonneg : 0 ≤ Sg := Finset.sum_nonneg fun a _ ↦ sq_nonneg (g a)
  by_cases hSfg : Sfg ≤ 0
  · exact le_trans hSfg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · have _hSfg_pos : 0 < Sfg := lt_of_not_ge hSfg
    by_cases hSf_zero : Sf = 0
    · have hf0 : ∀ a : α, f a = 0 := by
        intro a
        have hsq0 : f a ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg (f b))).mp hSf_zero a
            (Finset.mem_univ a)
        exact sq_eq_zero_iff.mp hsq0
      have hSfg0 : Sfg = 0 := Finset.sum_eq_zero fun a _ ↦ by simp [hf0 a]
      linarith
    · have hSf_pos : 0 < Sf := lt_of_le_of_ne hSf_nonneg (Ne.symm hSf_zero)
      have hquad : 0 ≤ ∑ a : α, (f a * Sfg - g a * Sf) ^ 2 :=
        Finset.sum_nonneg fun a _ ↦ sq_nonneg _
      have hexp : ∑ a : α, (f a * Sfg - g a * Sf) ^ 2 = Sf * (Sf * Sg - Sfg ^ 2) := by
        have h1 : ∀ a : α, (f a * Sfg - g a * Sf) ^ 2 =
            f a ^ 2 * Sfg ^ 2 - 2 * (f a * g a) * (Sfg * Sf) + g a ^ 2 * Sf ^ 2 := by
          intro a; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum]
        change Sf * Sfg ^ 2 - 2 * Sfg * (Sfg * Sf) + Sg * Sf ^ 2 = Sf * (Sf * Sg - Sfg ^ 2)
        ring
      rw [hexp] at hquad
      have hdiff : 0 ≤ Sf * Sg - Sfg ^ 2 := nonneg_of_mul_nonneg_right hquad hSf_pos
      have hsq_le : Sfg ^ 2 ≤ (Real.sqrt Sf * Real.sqrt Sg) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hSf_nonneg, Real.sq_sqrt hSg_nonneg]
        linarith
      exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Vector complex inner product Cauchy–Schwarz bound. -/
theorem re_vec_inner_le_sqrt {I : Type*} [Fintype I] (u w : I → ℂ) :
    Complex.re (∑ i : I, star (u i) * w i) ≤
      Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq w) := by
  let f : I × Bool → ℝ := fun p ↦ if p.2 then (u p.1).re else (u p.1).im
  let g : I × Bool → ℝ := fun p ↦ if p.2 then (w p.1).re else (w p.1).im
  have hLHS : Complex.re (∑ i : I, star (u i) * w i) = ∑ p : I × Bool, f p * g p := by
    simp [f, g, Fintype.sum_prod_type, Complex.mul_re]
  have hU : vecNormSq u = ∑ p : I × Bool, f p ^ 2 := by
    simp [vecNormSq, f, Fintype.sum_prod_type, Complex.normSq_apply, sq]
  have hW : vecNormSq w = ∑ p : I × Bool, g p ^ 2 := by
    simp [vecNormSq, g, Fintype.sum_prod_type, Complex.normSq_apply, sq]
  rw [hLHS, hU, hW]
  exact real_sum_mul_le_sqrt_mul_sqrt f g

/-- Frobenius Cauchy–Schwarz inequality: $\operatorname{Re}\operatorname{Tr}(A^H B) \le \|A\|_F \|B\|_F$. -/
theorem re_trace_conjTranspose_mul_le_frobNorm {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) :
    Complex.re (Matrix.trace (Aᴴ * B)) ≤ frobNorm A * frobNorm B := by
  let u : I × J → ℂ := fun p ↦ A p.1 p.2
  let w : I × J → ℂ := fun p ↦ B p.1 p.2
  have hLHS : Complex.re (Matrix.trace (Aᴴ * B)) =
      Complex.re (∑ p : I × J, star (u p) * w p) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, u, w,
      Fintype.sum_prod_type]
    congr 1
    exact Finset.sum_comm
  have hA : frobNorm A = Real.sqrt (vecNormSq u) := by
    simp [frobNorm, frobNormSq, vecNormSq, u, Fintype.sum_prod_type]
  have hB : frobNorm B = Real.sqrt (vecNormSq w) := by
    simp [frobNorm, frobNormSq, vecNormSq, w, Fintype.sum_prod_type]
  rw [hLHS, hA, hB]
  exact re_vec_inner_le_sqrt u w

theorem isOpContraction_zero {I J : Type*} [Fintype I] [Fintype J] :
    IsOpContraction (0 : Matrix I J ℂ) := by
  intro v
  have h0 : vecNormSq ((0 : Matrix I J ℂ).mulVec v) = 0 := by
    simp [vecNormSq]
  rw [h0]
  exact vecNormSq_nonneg v

theorem isOpContraction_one {I : Type*} [Fintype I] [DecidableEq I] :
    IsOpContraction (1 : Matrix I I ℂ) := by
  intro v
  simp

/-- Adjoint invariance of the Euclidean $\ell^2$ operator contraction condition:
$\|U\|_{2 \to 2} \le 1 \implies \|U^H\|_{2 \to 2} \le 1$. -/
theorem isOpContraction_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    {U : Matrix I J ℂ} (hU : IsOpContraction U) :
    IsOpContraction Uᴴ := by
  intro w
  let v : J → ℂ := Uᴴ.mulVec w
  have hAdj : ∑ j : J, star (v j) * v j = ∑ i : I, star (w i) * (U.mulVec v i) := by
    have hL : ∑ j : J, star (v j) * v j =
        ∑ j : J, ∑ i : I, star (w i) * (U i j * v j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change star ((Uᴴ.mulVec w) j) * v j = ∑ i : I, star (w i) * (U i j * v j)
      simp only [mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', star_star,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mulVec, dotProduct, Finset.mul_sum]
  have hReL : Complex.re (∑ j : J, star (v j) * v j) = vecNormSq v := by
    simp only [Complex.re_sum, re_star_mul_self, vecNormSq]
  have hCS : vecNormSq v ≤ Real.sqrt (vecNormSq w) * Real.sqrt (vecNormSq (U.mulVec v)) := by
    rw [← hReL, hAdj]
    exact re_vec_inner_le_sqrt w (U.mulVec v)
  have hStep : vecNormSq v ≤ Real.sqrt (vecNormSq w) * Real.sqrt (vecNormSq v) :=
    le_trans hCS (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hU v)) (Real.sqrt_nonneg _))
  by_cases hv : Real.sqrt (vecNormSq v) = 0
  · have hv0 : vecNormSq v = 0 :=
      (Real.sqrt_eq_zero (vecNormSq_nonneg v)).mp hv
    change vecNormSq v ≤ vecNormSq w
    rw [hv0]
    exact vecNormSq_nonneg w
  · have hv_pos : 0 < Real.sqrt (vecNormSq v) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hv)
    have hStep' : Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq v) ≤
        Real.sqrt (vecNormSq w) * Real.sqrt (vecNormSq v) := by
      rwa [Real.mul_self_sqrt (vecNormSq_nonneg v)]
    have hsqrt_le : Real.sqrt (vecNormSq v) ≤ Real.sqrt (vecNormSq w) :=
      le_of_mul_le_mul_right hStep' hv_pos
    have hmul_le : Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq v) ≤
        Real.sqrt (vecNormSq w) * Real.sqrt (vecNormSq w) :=
      mul_le_mul hsqrt_le hsqrt_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simpa [Real.mul_self_sqrt (vecNormSq_nonneg v),
      Real.mul_self_sqrt (vecNormSq_nonneg w)] using hmul_le

theorem isOpContraction_conjTranspose_iff {I J : Type*} [Fintype I] [Fintype J]
    (U : Matrix I J ℂ) :
    IsOpContraction Uᴴ ↔ IsOpContraction U :=
  ⟨fun h ↦ by simpa using isOpContraction_conjTranspose h, isOpContraction_conjTranspose⟩

/-- Left multiplication by an $\ell^2$ contraction does not increase the Frobenius norm. -/
theorem frobNormSq_mul_le_of_isOpContraction {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {U : Matrix I J ℂ} (hU : IsOpContraction U) (Y : Matrix J K ℂ) :
    frobNormSq (U * Y) ≤ frobNormSq Y := by
  have hL : frobNormSq (U * Y) = ∑ k : K, vecNormSq (U.mulVec (fun j ↦ Y j k)) := by
    rw [frobNormSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [vecNormSq, mulVec, dotProduct, Matrix.mul_apply]
  have hR : frobNormSq Y = ∑ k : K, vecNormSq (fun j ↦ Y j k) := by
    rw [frobNormSq, Finset.sum_comm]
    rfl
  rw [hL, hR]
  exact Finset.sum_le_sum fun k _ ↦ hU (fun j ↦ Y j k)

theorem frobNorm_mul_le_of_isOpContraction {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {U : Matrix I J ℂ} (hU : IsOpContraction U) (Y : Matrix J K ℂ) :
    frobNorm (U * Y) ≤ frobNorm Y :=
  Real.sqrt_le_sqrt (frobNormSq_mul_le_of_isOpContraction hU Y)

theorem frobNorm_conjTranspose_mul_le_of_isOpContraction
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (X : Matrix I K ℂ) {U : Matrix I J ℂ} (hU : IsOpContraction U) :
    frobNorm (Xᴴ * U) ≤ frobNorm X := by
  have hSq : frobNormSq (Xᴴ * U) ≤ frobNormSq X := by
    rw [← frobNormSq_conjTranspose (Xᴴ * U), conjTranspose_mul, conjTranspose_conjTranspose]
    exact frobNormSq_mul_le_of_isOpContraction (isOpContraction_conjTranspose hU) X
  exact Real.sqrt_le_sqrt hSq

theorem traceNormSet_nonempty {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    (traceNormSet M).Nonempty :=
  ⟨0, 0, isOpContraction_zero, by simp⟩

theorem frobNormSq_one {J : Type*} [Fintype J] [DecidableEq J] :
    frobNormSq (1 : Matrix J J ℂ) = Fintype.card J := by
  have hrow : ∀ i : J, (∑ j : J, Complex.normSq ((1 : Matrix J J ℂ) i j)) = 1 := by
    intro i
    have h1 : ∀ j : J, Complex.normSq ((1 : Matrix J J ℂ) i j) = if i = j then (1 : ℝ) else 0 := by
      intro j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp [h1]
  simp [frobNormSq, hrow]

theorem bddAbove_traceNormSet {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    BddAbove (traceNormSet M) := by
  classical
  refine ⟨Real.sqrt (Fintype.card J) * frobNorm M, ?_⟩
  rintro r ⟨U, hU, rfl⟩
  have h1 : Complex.re (Matrix.trace (Uᴴ * M)) ≤ frobNorm U * frobNorm M :=
    re_trace_conjTranspose_mul_le_frobNorm U M
  have hU_sq : frobNormSq U ≤ Fintype.card J := by
    have hmul : frobNormSq (U * (1 : Matrix J J ℂ)) ≤ frobNormSq (1 : Matrix J J ℂ) :=
      frobNormSq_mul_le_of_isOpContraction hU 1
    rw [Matrix.mul_one, frobNormSq_one] at hmul
    exact hmul
  exact le_trans h1 (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hU_sq) (frobNorm_nonneg M))

/-- Nonnegativity of the variational trace norm (`U = 0`). -/
theorem traceNorm_nonneg {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    0 ≤ traceNorm M :=
  le_csSup (bddAbove_traceNormSet M) ⟨0, isOpContraction_zero, by simp⟩

/-- On positive semidefinite matrices, the variational trace norm coincides with the trace. -/
theorem traceNorm_of_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    traceNorm M = Complex.re (Matrix.trace M) := by
  apply le_antisymm
  · refine csSup_le (traceNormSet_nonempty M) ?_
    rintro r ⟨U, hU, rfl⟩
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
    have hEq : Uᴴ * M = (B * U)ᴴ * B := by
      rw [hB, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    have hBU : frobNorm (B * U) ≤ frobNorm B := by
      have hSq : frobNormSq (B * U) ≤ frobNormSq B := by
        rw [← frobNormSq_conjTranspose (B * U), conjTranspose_mul]
        exact le_trans (frobNormSq_mul_le_of_isOpContraction (isOpContraction_conjTranspose hU) Bᴴ)
          (le_of_eq (frobNormSq_conjTranspose B))
      exact Real.sqrt_le_sqrt hSq
    calc
      Complex.re (Matrix.trace (Uᴴ * M))
          = Complex.re (Matrix.trace ((B * U)ᴴ * B)) := by rw [hEq]
      _ ≤ frobNorm (B * U) * frobNorm B := re_trace_conjTranspose_mul_le_frobNorm (B * U) B
      _ ≤ frobNorm B * frobNorm B := mul_le_mul_of_nonneg_right hBU (frobNorm_nonneg B)
      _ = frobNormSq B := frobNorm_mul_self B
      _ = Complex.re (Matrix.trace (Bᴴ * B)) := (re_trace_conjTranspose_mul_self B).symm
      _ = Complex.re (Matrix.trace M) := by rw [hB, star_eq_conjTranspose]
  · exact le_csSup (bddAbove_traceNormSet M) ⟨1, isOpContraction_one, by simp⟩

/-- **Product–Frobenius Inequality:** $\|X Y\|_* \le \|X\|_F \|Y\|_F$ (completely SVD-free). -/
theorem traceNorm_mul_le_frobNorm {I K J : Type*} [Fintype I] [Fintype K] [Fintype J]
    (X : Matrix I K ℂ) (Y : Matrix K J ℂ) :
    traceNorm (X * Y) ≤ frobNorm X * frobNorm Y := by
  refine csSup_le (traceNormSet_nonempty (X * Y)) ?_
  rintro r ⟨U, hU, rfl⟩
  have hAssoc : Uᴴ * (X * Y) = (Xᴴ * U)ᴴ * Y := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  calc
    Complex.re (Matrix.trace (Uᴴ * (X * Y)))
        = Complex.re (Matrix.trace ((Xᴴ * U)ᴴ * Y)) := by rw [hAssoc]
    _ ≤ frobNorm (Xᴴ * U) * frobNorm Y := re_trace_conjTranspose_mul_le_frobNorm (Xᴴ * U) Y
    _ ≤ frobNorm X * frobNorm Y :=
        mul_le_mul_of_nonneg_right (frobNorm_conjTranspose_mul_le_of_isOpContraction X hU)
          (frobNorm_nonneg Y)

/-! ## Section 3: Middle-System Gauge Filtering & PPT Reduction Purity Inequality -/

/-- Right-factor gauge filter $\widetilde{C}_\Phi := (I_A \otimes G)\, C_\Phi\, (I_A \otimes G)^H$. -/
def filterRight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : Matrix B B ℂ) (C_Phi : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ G) * C_Phi * ((1 : Matrix A A ℂ) ⊗ₖ G)ᴴ

/-- Left-factor gauge filter $\widetilde{C}_\Psi := (K \otimes I_C)\, C_\Psi\, (K \otimes I_C)^H$. -/
def filterLeft {B C : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    (K : Matrix B B ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) : Matrix (B × C) (B × C) ℂ :=
  (K ⊗ₖ (1 : Matrix C C ℂ)) * C_Psi * (K ⊗ₖ (1 : Matrix C C ℂ))ᴴ

theorem one_kronecker_apply {A B : Type*} [DecidableEq A]
    (G : Matrix B B ℂ) (i j : A × B) :
    ((1 : Matrix A A ℂ) ⊗ₖ G) i j = if i.1 = j.1 then G i.2 j.2 else 0 := by
  by_cases h : i.1 = j.1 <;> simp [kroneckerMap_apply, Matrix.one_apply, h]

theorem kronecker_one_apply {B C : Type*} [DecidableEq C]
    (K : Matrix B B ℂ) (i j : B × C) :
    (K ⊗ₖ (1 : Matrix C C ℂ)) i j = if i.2 = j.2 then K i.1 j.1 else 0 := by
  by_cases h : i.2 = j.2 <;> simp [kroneckerMap_apply, Matrix.one_apply, h]

theorem filterRight_apply {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : Matrix B B ℂ) (C_Phi : Matrix (A × B) (A × B) ℂ) (i j : A × B) :
    filterRight G C_Phi i j =
      ∑ b₁ : B, ∑ b₂ : B, G i.2 b₁ * C_Phi (i.1, b₁) (j.1, b₂) * star (G j.2 b₂) := by
  have hInner : ∀ x : A, ∀ y : B,
      (∑ a₁ : A, ∑ b₁ : B, (if i.1 = a₁ then G i.2 b₁ else 0) * C_Phi (a₁, b₁) (x, y)) =
        ∑ b₁ : B, G i.2 b₁ * C_Phi (i.1, b₁) (x, y) := by
    intro x y
    simp [ite_mul, zero_mul]
  have hOuter : ∀ x : A, ∀ y : B,
      (∑ b₁ : B, G i.2 b₁ * C_Phi (i.1, b₁) (x, y)) * (if j.1 = x then star (G j.2 y) else 0) =
        if j.1 = x then ∑ b₁ : B, G i.2 b₁ * C_Phi (i.1, b₁) (x, y) * star (G j.2 y) else 0 := by
    intro x y
    by_cases h : j.1 = x <;> simp [h, Finset.sum_mul]
  simp only [filterRight, Matrix.mul_apply, conjTranspose_apply, one_kronecker_apply,
    Fintype.sum_prod_type, apply_ite star, star_zero, hInner, hOuter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]

theorem filterLeft_apply {B C : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    (K : Matrix B B ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) (i j : B × C) :
    filterLeft K C_Psi i j =
      ∑ b₁ : B, ∑ b₂ : B, K i.1 b₁ * C_Psi (b₁, i.2) (b₂, j.2) * star (K j.1 b₂) := by
  have hInner : ∀ x : B, ∀ y : C,
      (∑ b₁ : B, ∑ c₁ : C, (if i.2 = c₁ then K i.1 b₁ else 0) * C_Psi (b₁, c₁) (x, y)) =
        ∑ b₁ : B, K i.1 b₁ * C_Psi (b₁, i.2) (x, y) := by
    intro x y
    simp [ite_mul, zero_mul]
  simp only [filterLeft, Matrix.mul_apply, conjTranspose_apply, kronecker_one_apply,
    Fintype.sum_prod_type, apply_ite star, star_zero, hInner, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem partialTransposeRight_filterRight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : Matrix B B ℂ) (C_Phi : Matrix (A × B) (A × B) ℂ) :
    partialTransposeRight (filterRight G C_Phi) =
      filterRight (G.map star) (partialTransposeRight C_Phi) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [partialTransposeRight, filterRight_apply, Matrix.map_apply, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

theorem partialTransposeRight_filterLeft {B C : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    (K : Matrix B B ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) :
    partialTransposeRight (filterLeft K C_Psi) =
      filterLeft K (partialTransposeRight C_Psi) := by
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  simp [partialTransposeRight, filterLeft_apply]

/-- Right middle-system gauge filtering preserves `IsPPT`. -/
theorem isPPT_filterRight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : Matrix B B ℂ) {C_Phi : Matrix (A × B) (A × B) ℂ} (hPhi : IsPPT C_Phi) :
    IsPPT (filterRight G C_Phi) := by
  refine ⟨hPhi.1.mul_mul_conjTranspose_same ((1 : Matrix A A ℂ) ⊗ₖ G), ?_⟩
  rw [partialTransposeRight_filterRight]
  exact hPhi.2.mul_mul_conjTranspose_same ((1 : Matrix A A ℂ) ⊗ₖ G.map star)

/-- Left middle-system gauge filtering preserves `IsPPT`. -/
theorem isPPT_filterLeft {B C : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    (K : Matrix B B ℂ) {C_Psi : Matrix (B × C) (B × C) ℂ} (hPsi : IsPPT C_Psi) :
    IsPPT (filterLeft K C_Psi) := by
  refine ⟨hPsi.1.mul_mul_conjTranspose_same (K ⊗ₖ (1 : Matrix C C ℂ)), ?_⟩
  rw [partialTransposeRight_filterLeft]
  exact hPsi.2.mul_mul_conjTranspose_same (K ⊗ₖ (1 : Matrix C C ℂ))

theorem partialTraceLeft_filterRight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : Matrix B B ℂ) (C_Phi : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft (filterRight G C_Phi) = G * partialTraceLeft C_Phi * Gᴴ := by
  ext b₁ b₂
  calc
    partialTraceLeft (filterRight G C_Phi) b₁ b₂
        = ∑ a : A, ∑ x : B, ∑ y : B, G b₁ x * C_Phi (a, x) (a, y) * star (G b₂ y) := by
            simp [partialTraceLeft, filterRight_apply]
    _ = ∑ x : B, ∑ a : A, ∑ y : B, G b₁ x * C_Phi (a, x) (a, y) * star (G b₂ y) :=
          Finset.sum_comm
    _ = ∑ x : B, ∑ y : B, ∑ a : A, G b₁ x * C_Phi (a, x) (a, y) * star (G b₂ y) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ y : B, ∑ x : B, ∑ a : A, G b₁ x * C_Phi (a, x) (a, y) * star (G b₂ y) :=
          Finset.sum_comm
    _ = (G * partialTraceLeft C_Phi * Gᴴ) b₁ b₂ := by
          simp [partialTraceLeft, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul,
            Finset.mul_sum, mul_assoc]

theorem partialTraceRight_filterLeft {B C : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    (K : Matrix B B ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) :
    partialTraceRight (filterLeft K C_Psi) = K * partialTraceRight C_Psi * Kᴴ := by
  ext b₁ b₂
  calc
    partialTraceRight (filterLeft K C_Psi) b₁ b₂
        = ∑ c : C, ∑ x : B, ∑ y : B, K b₁ x * C_Psi (x, c) (y, c) * star (K b₂ y) := by
            simp [partialTraceRight, filterLeft_apply]
    _ = ∑ x : B, ∑ c : C, ∑ y : B, K b₁ x * C_Psi (x, c) (y, c) * star (K b₂ y) :=
          Finset.sum_comm
    _ = ∑ x : B, ∑ y : B, ∑ c : C, K b₁ x * C_Psi (x, c) (y, c) * star (K b₂ y) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ y : B, ∑ x : B, ∑ c : C, K b₁ x * C_Psi (x, c) (y, c) * star (K b₂ y) :=
          Finset.sum_comm
    _ = (K * partialTraceRight C_Psi * Kᴴ) b₁ b₂ := by
          simp [partialTraceRight, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul,
            Finset.mul_sum, mul_assoc]

/-- Realignment covariance of right middle-system filtering:
$\mathcal{R}(\widetilde{C}_\Phi) = \mathcal{R}(C_\Phi)\, (G^T \otimes G^H)$. -/
theorem realign_filterRight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (G : Matrix B B ℂ) (C_Phi : Matrix (A × B) (A × B) ℂ) :
    realign (filterRight G C_Phi) = realign C_Phi * (Gᵀ ⊗ₖ Gᴴ) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [realign, filterRight_apply, Matrix.mul_apply, kroneckerMap_apply, transpose_apply,
    conjTranspose_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Realignment covariance of left middle-system filtering:
$\mathcal{R}(\widetilde{C}_\Psi) = (K \otimes \overline{K})\, \mathcal{R}(C_\Psi)$. -/
theorem realign_filterLeft {B C : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    (K : Matrix B B ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) :
    realign (filterLeft K C_Psi) = (K ⊗ₖ K.map star) * realign C_Psi := by
  ext ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [realign, filterLeft_apply, Matrix.mul_apply, kroneckerMap_apply, Matrix.map_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Gauge cancellation across the middle system when $G^T K = I_B$:
$\mathcal{R}(\widetilde{C}_\Phi)\, \mathcal{R}(\widetilde{C}_\Psi) = \mathcal{R}(C_{\Psi \circ \Phi})$. -/
theorem realign_filterRight_mul_filterLeft {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {G K : Matrix B B ℂ} (hGK : Gᵀ * K = 1)
    (C_Phi : Matrix (A × B) (A × B) ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ) :
    realign (filterRight G C_Phi) * realign (filterLeft K C_Psi) =
      realign (compChoi C_Phi C_Psi) := by
  have hConj : Gᴴ * K.map star = 1 := by
    have hmap := congrArg (Matrix.map · (star : ℂ → ℂ)) hGK
    have hL : (Gᵀ * K).map (star : ℂ → ℂ) = Gᴴ * K.map star := by
      ext i j
      simp [Matrix.mul_apply, conjTranspose_apply, transpose_apply]
    have hR : (1 : Matrix B B ℂ).map (star : ℂ → ℂ) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rwa [hL, hR] at hmap
  have hKron : (Gᵀ ⊗ₖ Gᴴ) * (K ⊗ₖ K.map star) = (1 : Matrix (B × B) (B × B) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hGK, hConj, Matrix.one_kronecker_one]
  rw [realign_filterRight, realign_filterLeft, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Gᵀ ⊗ₖ Gᴴ), hKron, Matrix.one_mul, ← realign_compChoi]

/-- **PPT Reduction Purity Inequality (Left Reduction):**
For every bipartite PPT operator $C$, $\|C\|_F^2 \le \|\operatorname{Tr}_X C\|_F^2$.
Proved via an exact antisymmetric complex sum-of-squares identity on the Gram factorizations
$C = A^H A$ and $C^{T_Y} = B^H B$. -/
theorem frobNormSq_le_partialTraceLeft_of_isPPT {X Y : Type*} [Fintype X] [Fintype Y]
    {C : Matrix (X × Y) (X × Y) ℂ} (hPPT : IsPPT C) :
    frobNormSq C ≤ frobNormSq (partialTraceLeft C) := by
  classical
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hPPT.1.nonneg
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hPPT.2.nonneg
  rw [star_eq_conjTranspose] at hA hB
  have hC_entry : ∀ p q : X × Y, C p q = ∑ s : X × Y, star (A s p) * A s q := by
    intro p q
    simpa [Matrix.mul_apply, conjTranspose_apply] using congrFun (congrFun hA p) q
  have hPT_entry : ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
      C (x₁, y₁) (x₂, y₂) = ∑ r : X × Y, star (B r (x₁, y₂)) * B r (x₂, y₁) := by
    intro x₁ x₂ y₁ y₂
    have h := congrFun (congrFun hB (x₁, y₂)) (x₂, y₁)
    simpa [partialTransposeRight, Matrix.mul_apply, conjTranspose_apply] using h
  let Z : (X × Y) → (X × Y) → X → X → ℂ :=
    fun s r x₁ x₂ ↦ ∑ y : Y, star (A s (x₁, y)) * star (B r (x₂, y))
  have hSwap6 : ∀ F : (X × Y) → (X × Y) → X → X → Y → Y → ℂ,
      (∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X, ∑ y₁ : Y, ∑ y₂ : Y, F s r x₁ x₂ y₁ y₂) =
        ∑ x₁ : X, ∑ x₂ : X, ∑ y₁ : Y, ∑ y₂ : Y, ∑ s : X × Y, ∑ r : X × Y, F s r x₁ x₂ y₁ y₂ := by
    intro F
    calc
      (∑ s, ∑ r, ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, F s r x₁ x₂ y₁ y₂)
          = ∑ p : (X × Y) × (X × Y), ∑ q : (X × X) × (Y × Y),
              F p.1 p.2 q.1.1 q.1.2 q.2.1 q.2.2 := by
              simp [Fintype.sum_prod_type]
      _ = ∑ q : (X × X) × (Y × Y), ∑ p : (X × Y) × (X × Y),
              F p.1 p.2 q.1.1 q.1.2 q.2.1 q.2.2 := Finset.sum_comm
      _ = ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, ∑ s, ∑ r, F s r x₁ x₂ y₁ y₂ := by
              simp [Fintype.sum_prod_type]
  have hTerm1_C :
      (∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X, star (Z s r x₁ x₂) * Z s r x₁ x₂) =
        ∑ y₁ : Y, ∑ y₂ : Y, partialTraceLeft C y₂ y₁ * partialTraceLeft C y₁ y₂ := by
    have hRHS :
        ∑ y₁ : Y, ∑ y₂ : Y, partialTraceLeft C y₂ y₁ * partialTraceLeft C y₁ y₂ =
          ∑ x₁ : X, ∑ x₂ : X, ∑ y₁ : Y, ∑ y₂ : Y, C (x₁, y₂) (x₁, y₁) * C (x₂, y₁) (x₂, y₂) := by
      calc
        ∑ y₁ : Y, ∑ y₂ : Y, partialTraceLeft C y₂ y₁ * partialTraceLeft C y₁ y₂
            = ∑ y₁ : Y, ∑ y₂ : Y, ∑ x₁ : X, ∑ x₂ : X,
                C (x₁, y₂) (x₁, y₁) * C (x₂, y₁) (x₂, y₂) := by
                simp only [partialTraceLeft, Finset.sum_mul]
                simp only [Finset.mul_sum]
        _ = ∑ p : Y × Y, ∑ q : X × X, C (q.1, p.2) (q.1, p.1) * C (q.2, p.1) (q.2, p.2) := by
                simp [Fintype.sum_prod_type]
        _ = ∑ q : X × X, ∑ p : Y × Y, C (q.1, p.2) (q.1, p.1) * C (q.2, p.1) (q.2, p.2) :=
                Finset.sum_comm
        _ = ∑ x₁ : X, ∑ x₂ : X, ∑ y₁ : Y, ∑ y₂ : Y,
              C (x₁, y₂) (x₁, y₁) * C (x₂, y₁) (x₂, y₂) := by
                simp [Fintype.sum_prod_type]
    rw [hRHS]
    have hExpand :
        ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
          C (x₁, y₂) (x₁, y₁) * C (x₂, y₁) (x₂, y₂) =
            ∑ s : X × Y, ∑ r : X × Y,
              (A s (x₁, y₁) * B r (x₂, y₁)) * (star (A s (x₁, y₂)) * star (B r (x₂, y₂))) := by
      intro x₁ x₂ y₁ y₂
      rw [hC_entry (x₁, y₂) (x₁, y₁), hPT_entry x₂ x₂ y₁ y₂, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    simp_rw [hExpand]
    rw [← hSwap6 (fun s r x₁ x₂ y₁ y₂ ↦
      (A s (x₁, y₁) * B r (x₂, y₁)) * (star (A s (x₁, y₂)) * star (B r (x₂, y₂))))]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
    simp only [Z, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hTerm2_C :
      (∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X, star (Z s r x₁ x₂) * Z s r x₂ x₁) =
        ∑ x₁ : X, ∑ x₂ : X, ∑ y₁ : Y, ∑ y₂ : Y, C (x₂, y₂) (x₁, y₁) * C (x₁, y₁) (x₂, y₂) := by
    have hExpand :
        ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y,
          C (x₂, y₂) (x₁, y₁) * C (x₁, y₁) (x₂, y₂) =
            ∑ s : X × Y, ∑ r : X × Y,
              (A s (x₁, y₁) * B r (x₂, y₁)) * (star (A s (x₂, y₂)) * star (B r (x₁, y₂))) := by
      intro x₁ x₂ y₁ y₂
      rw [hC_entry (x₂, y₂) (x₁, y₁), hPT_entry x₁ x₂ y₁ y₂, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    simp_rw [hExpand]
    rw [← hSwap6 (fun s r x₁ x₂ y₁ y₂ ↦
      (A s (x₁, y₁) * B r (x₂, y₁)) * (star (A s (x₂, y₂)) * star (B r (x₁, y₂))))]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
    simp only [Z, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hHermPTL : (partialTraceLeft C).IsHermitian := (posSemidef_partialTraceLeft hPPT.1).isHermitian
  have hHermC : C.IsHermitian := hPPT.1.isHermitian
  have hTerm1_re :
      (∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X, Complex.normSq (Z s r x₁ x₂)) =
        frobNormSq (partialTraceLeft C) := by
    have h1 := congrArg Complex.re hTerm1_C
    have hL : Complex.re (∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X,
        star (Z s r x₁ x₂) * Z s r x₁ x₂) =
          ∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X, Complex.normSq (Z s r x₁ x₂) := by
      simp only [Complex.re_sum, re_star_mul_self]
    have hR : Complex.re (∑ y₁ : Y, ∑ y₂ : Y, partialTraceLeft C y₂ y₁ * partialTraceLeft C y₁ y₂) =
        frobNormSq (partialTraceLeft C) := by
      have hEntry : ∀ y₁ y₂ : Y, partialTraceLeft C y₂ y₁ = star (partialTraceLeft C y₁ y₂) := by
        intro y₁ y₂
        simpa [conjTranspose_apply] using (congrFun (congrFun hHermPTL.eq y₂) y₁).symm
      have hSumEq :
          (∑ y₁ : Y, ∑ y₂ : Y, partialTraceLeft C y₂ y₁ * partialTraceLeft C y₁ y₂) =
            ∑ y₁ : Y, ∑ y₂ : Y, star (partialTraceLeft C y₁ y₂) * partialTraceLeft C y₁ y₂ :=
        Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ by rw [hEntry y₁ y₂]
      rw [hSumEq]
      simp only [Complex.re_sum, re_star_mul_self, frobNormSq]
    linarith
  have hTerm2_re :
      Complex.re (∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X,
        star (Z s r x₁ x₂) * Z s r x₂ x₁) = frobNormSq C := by
    rw [hTerm2_C]
    have hEntry : ∀ p q : X × Y, C q p = star (C p q) := by
      intro p q
      simpa [conjTranspose_apply] using (congrFun (congrFun hHermC.eq q) p).symm
    have hSumEq :
        (∑ x₁ : X, ∑ x₂ : X, ∑ y₁ : Y, ∑ y₂ : Y, C (x₂, y₂) (x₁, y₁) * C (x₁, y₁) (x₂, y₂)) =
          ∑ x₁ : X, ∑ x₂ : X, ∑ y₁ : Y, ∑ y₂ : Y,
            star (C (x₁, y₁) (x₂, y₂)) * C (x₁, y₁) (x₂, y₂) :=
      Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
        Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ by
          rw [hEntry (x₁, y₁) (x₂, y₂)]
    rw [hSumEq]
    simp only [Complex.re_sum, re_star_mul_self, frobNormSq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    exact Finset.sum_comm
  have hSoS_nonneg :
      0 ≤ ∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X,
        Complex.normSq (Z s r x₁ x₂ - Z s r x₂ x₁) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hNormSub : ∀ z w : ℂ,
      Complex.normSq (z - w) =
        Complex.normSq z + Complex.normSq w - 2 * Complex.re (star z * w) := by
    intro z w
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      RCLike.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hSwapNorm :
      (∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X, Complex.normSq (Z s r x₂ x₁)) =
        ∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X, Complex.normSq (Z s r x₁ x₂) := by
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    exact Finset.sum_comm
  have hSoS_eval :
      (∑ s : X × Y, ∑ r : X × Y, ∑ x₁ : X, ∑ x₂ : X,
        Complex.normSq (Z s r x₁ x₂ - Z s r x₂ x₁)) =
          2 * frobNormSq (partialTraceLeft C) - 2 * frobNormSq C := by
    simp_rw [hNormSub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hSwapNorm, hTerm1_re]
    simp only [← Complex.re_sum] at hTerm2_re ⊢
    linarith
  linarith

/-- Swapping bipartite tensor factors preserves `IsPPT`. -/
theorem isPPT_submatrix_swap {X Y : Type*} {C : Matrix (X × Y) (X × Y) ℂ} (hPPT : IsPPT C) :
    IsPPT (C.submatrix Prod.swap Prod.swap) := by
  refine ⟨hPPT.1.submatrix Prod.swap, ?_⟩
  have hEq : partialTransposeRight (C.submatrix Prod.swap Prod.swap) =
      ((partialTransposeRight C)ᵀ).submatrix Prod.swap Prod.swap := by
    ext ⟨y₁, x₁⟩ ⟨y₂, x₂⟩
    rfl
  rw [hEq]
  exact hPPT.2.transpose.submatrix Prod.swap

/-- **PPT Reduction Purity Inequality (Right Reduction):**
For every bipartite PPT operator $C$, $\|C\|_F^2 \le \|\operatorname{Tr}_Y C\|_F^2$. -/
theorem frobNormSq_le_partialTraceRight_of_isPPT {X Y : Type*} [Fintype X] [Fintype Y]
    {C : Matrix (X × Y) (X × Y) ℂ} (hPPT : IsPPT C) :
    frobNormSq C ≤ frobNormSq (partialTraceRight C) := by
  have hLeft := frobNormSq_le_partialTraceLeft_of_isPPT (isPPT_submatrix_swap hPPT)
  have hFrob : frobNormSq (C.submatrix Prod.swap Prod.swap) = frobNormSq C := by
    let hEquiv : (Y × X) × (Y × X) ≃ (X × Y) × (X × Y) :=
      Equiv.prodCongr (Equiv.prodComm Y X) (Equiv.prodComm Y X)
    calc
      frobNormSq (C.submatrix Prod.swap Prod.swap)
          = ∑ p : (Y × X) × (Y × X), Complex.normSq (C p.1.swap p.2.swap) := by
              simp [frobNormSq, Fintype.sum_prod_type]
      _ = ∑ q : (X × Y) × (X × Y), Complex.normSq (C q.1 q.2) :=
              Fintype.sum_equiv hEquiv _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      _ = frobNormSq C := by simp [frobNormSq, Fintype.sum_prod_type]
  have hPT : partialTraceLeft (C.submatrix Prod.swap Prod.swap) = partialTraceRight C := rfl
  rwa [hFrob, hPT] at hLeft

theorem frobNorm_le_partialTraceLeft_of_isPPT {X Y : Type*} [Fintype X] [Fintype Y]
    {C : Matrix (X × Y) (X × Y) ℂ} (hPPT : IsPPT C) :
    frobNorm C ≤ frobNorm (partialTraceLeft C) :=
  Real.sqrt_le_sqrt (frobNormSq_le_partialTraceLeft_of_isPPT hPPT)

theorem frobNorm_le_partialTraceRight_of_isPPT {X Y : Type*} [Fintype X] [Fintype Y]
    {C : Matrix (X × Y) (X × Y) ℂ} (hPPT : IsPPT C) :
    frobNorm C ≤ frobNorm (partialTraceRight C) :=
  Real.sqrt_le_sqrt (frobNormSq_le_partialTraceRight_of_isPPT hPPT)

/-! ## Section 4: Spectral `PosDef` Geometric-Mean Balancing & Universal $\mathrm{PPT}^2$ Ceiling -/

/-- Adding $\varepsilon I$ ($\varepsilon > 0$) regularizes any positive semidefinite matrix into a
strictly positive definite matrix. -/
theorem posDef_add_eps_one {B : Type*} [Fintype B] [DecidableEq B]
    {P : Matrix B B ℂ} (hP : P.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (P + (ε : ℂ) • (1 : Matrix B B ℂ)).PosDef := by
  have hHerm : (P + (ε : ℂ) • (1 : Matrix B B ℂ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, hP.isHermitian.eq, conjTranspose_smul, conjTranspose_one,
      RCLike.star_def, Complex.conj_ofReal]
  refine PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  obtain ⟨b₀, hb₀⟩ : ∃ b : B, x b ≠ 0 := Function.ne_iff.mp hx
  have hSplit : star x ⬝ᵥ (P + (ε : ℂ) • (1 : Matrix B B ℂ)) *ᵥ x =
      star x ⬝ᵥ (P *ᵥ x) + (ε : ℂ) * (star x ⬝ᵥ x) := by
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [hSplit]
  have h1 : (0 : ℂ) ≤ star x ⬝ᵥ (P *ᵥ x) := hP.dotProduct_mulVec_nonneg x
  have hNormEq : star x ⬝ᵥ x = ((vecNormSq x : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, vecNormSq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    apply Complex.ext
    · simp [Complex.normSq_apply, Complex.mul_re]
    · simp [Complex.mul_im]; ring
  have hVecPos : 0 < vecNormSq x := by
    have hb_pos : 0 < Complex.normSq (x b₀) := Complex.normSq_pos.mpr hb₀
    have hle : Complex.normSq (x b₀) ≤ vecNormSq x :=
      Finset.single_le_sum (fun b _ ↦ Complex.normSq_nonneg (x b)) (Finset.mem_univ b₀)
    linarith
  have h2 : (0 : ℂ) < (ε : ℂ) * (star x ⬝ᵥ x) := by
    rw [hNormEq, ← Complex.ofReal_mul]
    exact Complex.zero_lt_real.mpr (mul_pos hε hVecPos)
  exact add_pos_of_nonneg_of_pos h1 h2

/-- Unitary conjugation of a strictly positive real diagonal matrix is `PosDef`. -/
theorem posDef_unitary_conj_real_diagonal {B : Type*} [Fintype B] [DecidableEq B]
    (U : Matrix B B ℂ) (hU : U * Uᴴ = 1) (r : B → ℝ) (hr : ∀ b : B, 0 < r b) :
    (U * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ).PosDef := by
  have hHerm : (U * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ).IsHermitian := by
    have hDiagH : (diagonal (fun b ↦ (r b : ℂ))).IsHermitian := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [RCLike.star_def]
      · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDiagH.eq,
      Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  let w : B → ℂ := Uᴴ *ᵥ x
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hUx : (U * Uᴴ) *ᵥ x = 0 := by
      rw [← mulVec_mulVec]
      change U *ᵥ w = 0
      rw [hw0, mulVec_zero]
    rw [hU, one_mulVec] at hUx
    exact hx hUx
  obtain ⟨b₀, hb₀⟩ : ∃ b : B, w b ≠ 0 := Function.ne_iff.mp hw_ne
  have hQuad : star x ⬝ᵥ (U * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ) *ᵥ x =
      (((∑ b : B, r b * Complex.normSq (w b)) : ℝ) : ℂ) := by
    have hAssoc : (U * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ) *ᵥ x =
        U *ᵥ (diagonal (fun b ↦ (r b : ℂ)) *ᵥ w) := by
      simp [w, mulVec_mulVec, Matrix.mul_assoc]
    rw [hAssoc, dotProduct_mulVec]
    have hStar : star x ᵥ* U = star w := by
      ext b
      simp [w, vecMul, mulVec, dotProduct, conjTranspose_apply, mul_comm]
    rw [hStar]
    simp only [dotProduct, Pi.star_apply, mulVec_diagonal, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  rw [hQuad]
  refine Complex.zero_lt_real.mpr ?_
  have hTermPos : 0 < r b₀ * Complex.normSq (w b₀) :=
    mul_pos (hr b₀) (Complex.normSq_pos.mpr hb₀)
  have hLe : r b₀ * Complex.normSq (w b₀) ≤ ∑ b : B, r b * Complex.normSq (w b) :=
    Finset.single_le_sum (fun b _ ↦ mul_nonneg (le_of_lt (hr b)) (Complex.normSq_nonneg (w b)))
      (Finset.mem_univ b₀)
  linarith

/-- Spectral square root and inverse square root of a `PosDef` matrix:
$A \succ 0 \implies \exists S, S_{\mathrm{inv}} \succ 0$ with $S^2 = A$ and
$S S_{\mathrm{inv}} = S_{\mathrm{inv}} S = I$. -/
theorem posDef_sqrt_and_inv {B : Type*} [Fintype B] [DecidableEq B]
    {A : Matrix B B ℂ} (hA : A.PosDef) :
    ∃ S S_inv : Matrix B B ℂ,
      S.PosDef ∧ S_inv.PosDef ∧ S * S = A ∧ S * S_inv = 1 ∧ S_inv * S = 1 := by
  let U : Matrix B B ℂ := (hA.1.eigenvectorUnitary : Matrix B B ℂ)
  have hU_mul_star : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hU_star_mul : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  let r : B → ℝ := fun b ↦ Real.sqrt (hA.1.eigenvalues b)
  let r_inv : B → ℝ := fun b ↦ (Real.sqrt (hA.1.eigenvalues b))⁻¹
  have hr_pos : ∀ b : B, 0 < r b := fun b ↦ Real.sqrt_pos.mpr (hA.eigenvalues_pos b)
  have hr_inv_pos : ∀ b : B, 0 < r_inv b := fun b ↦ inv_pos.mpr (hr_pos b)
  let S : Matrix B B ℂ := U * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ
  let S_inv : Matrix B B ℂ := U * diagonal (fun b ↦ (r_inv b : ℂ)) * Uᴴ
  refine ⟨S, S_inv, posDef_unitary_conj_real_diagonal U hU_mul_star r hr_pos,
    posDef_unitary_conj_real_diagonal U hU_mul_star r_inv hr_inv_pos, ?_, ?_, ?_⟩
  · have hSS : S * S = U * (diagonal (fun b ↦ (r b : ℂ)) * diagonal (fun b ↦ (r b : ℂ))) * Uᴴ := by
      dsimp [S]
      calc
        (U * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ) * (U * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ)
            = U * diagonal (fun b ↦ (r b : ℂ)) * (Uᴴ * U) * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ := by
                simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun b ↦ (r b : ℂ)) * diagonal (fun b ↦ (r b : ℂ))) * Uᴴ := by
                rw [hU_star_mul, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
    have hDiagSq : diagonal (fun b ↦ (r b : ℂ)) * diagonal (fun b ↦ (r b : ℂ)) =
        diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
      rw [diagonal_mul_diagonal]
      congr 1
      ext b
      dsimp [r, Function.comp]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hA.eigenvalues_pos b))]
    rw [hSS, hDiagSq]
    have hSpec := hA.1.spectral_theorem
    simpa [U, conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc] using hSpec.symm
  · dsimp [S, S_inv]
    have hMid : diagonal (fun b ↦ (r b : ℂ)) * diagonal (fun b ↦ (r_inv b : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := B) (α := ℂ) with b
      dsimp [r, r_inv]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (hr_pos b)), Complex.ofReal_one]
    calc
      (U * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ) * (U * diagonal (fun b ↦ (r_inv b : ℂ)) * Uᴴ)
          = U * diagonal (fun b ↦ (r b : ℂ)) * (Uᴴ * U) * diagonal (fun b ↦ (r_inv b : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun b ↦ (r b : ℂ)) * diagonal (fun b ↦ (r_inv b : ℂ))) * Uᴴ := by
              rw [hU_star_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMid, Matrix.mul_one, hU_mul_star]
  · dsimp [S, S_inv]
    have hMid : diagonal (fun b ↦ (r_inv b : ℂ)) * diagonal (fun b ↦ (r b : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := B) (α := ℂ) with b
      dsimp [r, r_inv]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (hr_pos b)), Complex.ofReal_one]
    calc
      (U * diagonal (fun b ↦ (r_inv b : ℂ)) * Uᴴ) * (U * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ)
          = U * diagonal (fun b ↦ (r_inv b : ℂ)) * (Uᴴ * U) * diagonal (fun b ↦ (r b : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun b ↦ (r_inv b : ℂ)) * diagonal (fun b ↦ (r b : ℂ))) * Uᴴ := by
              rw [hU_star_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMid, Matrix.mul_one, hU_mul_star]

/-- Sandwiching a `PosDef` matrix by an invertible Hermitian matrix preserves `PosDef`. -/
theorem posDef_sandwich_of_hermitian_inv {B : Type*} [Fintype B] [DecidableEq B]
    {Q S S_inv : Matrix B B ℂ} (hQ : Q.PosDef) (hS : S.IsHermitian) (hInv : S_inv * S = 1) :
    (S * Q * S).PosDef := by
  have hHerm : (S * Q * S).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hS.eq, hQ.1.eq, Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  let y : B → ℂ := S *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    have h1 : (S_inv * S) *ᵥ x = 0 := by
      rw [← mulVec_mulVec]
      change S_inv *ᵥ y = 0
      rw [hy0, mulVec_zero]
    rw [hInv, one_mulVec] at h1
    exact hx h1
  have hEq : star x ⬝ᵥ (S * Q * S) *ᵥ x = star y ⬝ᵥ (Q *ᵥ y) := by
    have hAssoc : (S * Q * S) *ᵥ x = S *ᵥ (Q *ᵥ y) := by
      simp [y, mulVec_mulVec, Matrix.mul_assoc]
    rw [hAssoc, dotProduct_mulVec]
    have hStar : star x ᵥ* S = star y := by
      nth_rw 1 [← hS.eq]
      ext b
      simp [y, vecMul, mulVec, dotProduct, conjTranspose_apply, mul_comm]
    rw [hStar]
  rw [hEq]
  exact hQ.dotProduct_mulVec_pos hy_ne

/-- **Geometric-Mean Gauge Balancing Lemma:**
For any $P, Q \succ 0$ on $B$, forming
$H = P^{-1/2} (P^{1/2} Q P^{1/2})^{1/2} P^{-1/2} \succ 0$ and $G = H^{1/2} \succ 0$ yields an
invertible Hermitian pair $(G, G_{\mathrm{inv}})$ such that
$G P G = G_{\mathrm{inv}} Q G_{\mathrm{inv}}$. -/
theorem exists_posDef_balancing_gauge {B : Type*} [Fintype B] [DecidableEq B]
    {P Q : Matrix B B ℂ} (hP : P.PosDef) (hQ : Q.PosDef) :
    ∃ G G_inv : Matrix B B ℂ,
      G.IsHermitian ∧ G_inv.IsHermitian ∧ G * G_inv = 1 ∧ G_inv * G = 1 ∧
        G * P * G = G_inv * Q * G_inv := by
  obtain ⟨S, S_inv, hS, hS_inv, hSS, hSS_inv, hS_invS⟩ := posDef_sqrt_and_inv hP
  have hSQS : (S * Q * S).PosDef := posDef_sandwich_of_hermitian_inv hQ hS.1 hS_invS
  obtain ⟨M, _, hM, _, hMM, _, _⟩ := posDef_sqrt_and_inv hSQS
  let H : Matrix B B ℂ := S_inv * M * S_inv
  have hH_pos : H.PosDef := posDef_sandwich_of_hermitian_inv hM hS_inv.1 hSS_inv
  have hHPH : H * P * H = Q := by
    dsimp [H]
    calc
      (S_inv * M * S_inv) * P * (S_inv * M * S_inv)
          = S_inv * M * (S_inv * S) * (S * S_inv) * M * S_inv := by
              rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = S_inv * (M * M) * S_inv := by
              rw [hS_invS, hSS_inv, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = (S_inv * S) * Q * (S * S_inv) := by
              rw [hMM]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hS_invS, hSS_inv, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨G, G_inv, hG, hG_inv, hGG, hGG_inv, hG_invG⟩ := posDef_sqrt_and_inv hH_pos
  refine ⟨G, G_inv, hG.1, hG_inv.1, hGG_inv, hG_invG, ?_⟩
  have h1 : G_inv * (H * P * H) * G_inv = G_inv * Q * G_inv := by rw [hHPH]
  have h2 : G_inv * (H * P * H) * G_inv = G * P * G := by
    rw [← hGG]
    calc
      G_inv * ((G * G) * P * (G * G)) * G_inv
          = (G_inv * G) * G * P * G * (G * G_inv) := by simp only [Matrix.mul_assoc]
      _ = G * P * G := by rw [hG_invG, hGG_inv, Matrix.one_mul, Matrix.mul_one]
  exact h2.symm.trans h1

/-- Monotonicity of squared Frobenius norm under adding a positive semidefinite matrix to a
positive semidefinite matrix: $0 \preceq M \implies 0 \preceq E \implies \|M\|_F^2 \le \|M + E\|_F^2$. -/
theorem frobNormSq_le_add_of_posSemidef {B : Type*} [Fintype B]
    {M E : Matrix B B ℂ} (hM : M.PosSemidef) (hE : E.PosSemidef) :
    frobNormSq M ≤ frobNormSq (M + E) := by
  classical
  have hME_herm : (M + E).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, hM.isHermitian.eq, hE.isHermitian.eq]
  rw [← re_trace_mul_self_of_isHermitian hM.isHermitian,
    ← re_trace_mul_self_of_isHermitian hME_herm]
  have hExpand : Matrix.trace ((M + E) * (M + E)) =
      Matrix.trace (M * M) + Matrix.trace (M * E) + Matrix.trace (E * M) +
        Matrix.trace (E * E) := by
    simp only [mul_add, add_mul, trace_add]
    ring
  rw [hExpand]
  have hEM : Matrix.trace (E * M) = Matrix.trace (M * E) := Matrix.trace_mul_comm E M
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  have hME_nonneg : 0 ≤ Complex.re (Matrix.trace (M * E)) := by
    have hCycle : Matrix.trace (M * E) = Matrix.trace (L * M * Lᴴ) := by
      rw [hL, star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    rw [hCycle]
    exact (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same L).trace_nonneg).1
  have hEE_nonneg : 0 ≤ Complex.re (Matrix.trace (E * E)) := by
    rw [re_trace_mul_self_of_isHermitian hE.isHermitian]
    exact frobNormSq_nonneg E
  simp only [Complex.add_re, hEM]
  linarith

/-- Regularized $\varepsilon$-ceiling: for every $\varepsilon > 0$,
$\|\mathcal{R}(C_{\Psi \circ \Phi})\|_* \le \operatorname{Re}\operatorname{Tr}((P_0 + \varepsilon I)(Q_0 + \varepsilon I))$. -/
theorem ccnr_traceNorm_compChoi_le_regularized
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (C_Phi : Matrix (A × B) (A × B) ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ)
    (hPhi : IsPPT C_Phi) (hPsi : IsPPT C_Psi) {ε : ℝ} (hε : 0 < ε) :
    traceNorm (realign (compChoi C_Phi C_Psi)) ≤
      Complex.re (Matrix.trace
        ((partialTraceLeft C_Phi + (ε : ℂ) • (1 : Matrix B B ℂ)) *
          ((partialTraceRight C_Psi)ᵀ + (ε : ℂ) • (1 : Matrix B B ℂ)))) := by
  let P₀ : Matrix B B ℂ := partialTraceLeft C_Phi
  let R₀ : Matrix B B ℂ := partialTraceRight C_Psi
  let Q₀ : Matrix B B ℂ := R₀ᵀ
  have hP₀ : P₀.PosSemidef := posSemidef_partialTraceLeft hPhi.1
  have hR₀ : R₀.PosSemidef := posSemidef_partialTraceRight hPsi.1
  have hQ₀ : Q₀.PosSemidef := hR₀.transpose
  let P_eps : Matrix B B ℂ := P₀ + (ε : ℂ) • (1 : Matrix B B ℂ)
  let Q_eps : Matrix B B ℂ := Q₀ + (ε : ℂ) • (1 : Matrix B B ℂ)
  obtain ⟨G, G_inv, hG_herm, hG_inv_herm, hGG_inv, hG_invG, hBal⟩ :=
    exists_posDef_balancing_gauge (posDef_add_eps_one hP₀ hε) (posDef_add_eps_one hQ₀ hε)
  let K : Matrix B B ℂ := G_invᵀ
  have hGK : Gᵀ * K = 1 := by
    dsimp [K]
    rw [← transpose_mul, hG_invG, transpose_one]
  have hEpsPSD : ((ε : ℂ) • (1 : Matrix B B ℂ)).PosSemidef :=
    (PosSemidef.one (n := B) (R := ℂ)).smul (Complex.zero_le_real.mpr (le_of_lt hε))
  have hBound1 : frobNorm (filterRight G C_Phi) ≤ frobNorm (G * P_eps * G) := by
    have h1 : frobNorm (filterRight G C_Phi) ≤ frobNorm (partialTraceLeft (filterRight G C_Phi)) :=
      frobNorm_le_partialTraceLeft_of_isPPT (isPPT_filterRight G hPhi)
    rw [partialTraceLeft_filterRight, hG_herm.eq] at h1
    have hM : (G * P₀ * G).PosSemidef := by
      simpa [hG_herm.eq] using hP₀.mul_mul_conjTranspose_same G
    have hE : (G * ((ε : ℂ) • (1 : Matrix B B ℂ)) * G).PosSemidef := by
      simpa [hG_herm.eq] using hEpsPSD.mul_mul_conjTranspose_same G
    have hSplit : G * P_eps * G = G * P₀ * G + G * ((ε : ℂ) • (1 : Matrix B B ℂ)) * G := by
      dsimp [P_eps]; simp [mul_add, add_mul]
    have h2 : frobNorm (G * P₀ * G) ≤ frobNorm (G * P_eps * G) := by
      rw [hSplit]
      exact Real.sqrt_le_sqrt (frobNormSq_le_add_of_posSemidef hM hE)
    exact le_trans h1 h2
  have hBound2 : frobNorm (filterLeft K C_Psi) ≤ frobNorm (G_inv * Q_eps * G_inv) := by
    have h1 : frobNorm (filterLeft K C_Psi) ≤ frobNorm (partialTraceRight (filterLeft K C_Psi)) :=
      frobNorm_le_partialTraceRight_of_isPPT (isPPT_filterLeft K hPsi)
    have hKRK_T : (partialTraceRight (filterLeft K C_Psi))ᵀ = G_inv * Q₀ * G_inv := by
      rw [partialTraceRight_filterLeft]
      have hK_T : Kᵀ = G_inv := by dsimp [K]; exact transpose_transpose G_inv
      have hK_H_T : (Kᴴ)ᵀ = G_inv := by
        have hEq : (Kᴴ)ᵀ = K.map star := by ext i j; rfl
        have hMap : K.map star = G_invᴴ := by ext i j; rfl
        rw [hEq, hMap, hG_inv_herm.eq]
      calc
        (K * R₀ * Kᴴ)ᵀ = (Kᴴ)ᵀ * (K * R₀)ᵀ := transpose_mul (K * R₀) Kᴴ
        _ = (Kᴴ)ᵀ * (R₀ᵀ * Kᵀ) := by rw [transpose_mul K R₀]
        _ = G_inv * Q₀ * G_inv := by rw [hK_H_T, hK_T, Matrix.mul_assoc]
    have h1' : frobNorm (filterLeft K C_Psi) ≤ frobNorm (G_inv * Q₀ * G_inv) := by
      rwa [← frobNorm_transpose (partialTraceRight (filterLeft K C_Psi)), hKRK_T] at h1
    have hM : (G_inv * Q₀ * G_inv).PosSemidef := by
      simpa [hG_inv_herm.eq] using hQ₀.mul_mul_conjTranspose_same G_inv
    have hE : (G_inv * ((ε : ℂ) • (1 : Matrix B B ℂ)) * G_inv).PosSemidef := by
      simpa [hG_inv_herm.eq] using hEpsPSD.mul_mul_conjTranspose_same G_inv
    have hSplit : G_inv * Q_eps * G_inv =
        G_inv * Q₀ * G_inv + G_inv * ((ε : ℂ) • (1 : Matrix B B ℂ)) * G_inv := by
      dsimp [Q_eps]; simp [mul_add, add_mul]
    have h2 : frobNorm (G_inv * Q₀ * G_inv) ≤ frobNorm (G_inv * Q_eps * G_inv) := by
      rw [hSplit]
      exact Real.sqrt_le_sqrt (frobNormSq_le_add_of_posSemidef hM hE)
    exact le_trans h1' h2
  have hW_herm : (G * P_eps * G).IsHermitian := by
    have hPepsH : P_eps.IsHermitian := (posDef_add_eps_one hP₀ hε).1
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hG_herm.eq, hPepsH.eq, Matrix.mul_assoc]
  have hW_sq : frobNorm (G * P_eps * G) * frobNorm (G_inv * Q_eps * G_inv) =
      Complex.re (Matrix.trace (P_eps * Q_eps)) := by
    rw [← hBal, frobNorm_mul_self, ← re_trace_mul_self_of_isHermitian hW_herm]
    congr 1
    nth_rw 2 [hBal]
    calc
      Matrix.trace ((G * P_eps * G) * (G_inv * Q_eps * G_inv))
          = Matrix.trace (G * P_eps * (G * G_inv) * Q_eps * G_inv) := by
              simp only [Matrix.mul_assoc]
      _ = Matrix.trace (G * (P_eps * Q_eps) * G_inv) := by
              rw [hGG_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((G_inv * G) * (P_eps * Q_eps)) := by
              rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = Matrix.trace (P_eps * Q_eps) := by rw [hG_invG, Matrix.one_mul]
  calc
    traceNorm (realign (compChoi C_Phi C_Psi))
        = traceNorm (realign (filterRight G C_Phi) * realign (filterLeft K C_Psi)) := by
            rw [realign_filterRight_mul_filterLeft hGK]
    _ ≤ frobNorm (realign (filterRight G C_Phi)) * frobNorm (realign (filterLeft K C_Psi)) :=
            traceNorm_mul_le_frobNorm _ _
    _ = frobNorm (filterRight G C_Phi) * frobNorm (filterLeft K C_Psi) := by
            rw [frobNorm_realign, frobNorm_realign]
    _ ≤ frobNorm (G * P_eps * G) * frobNorm (G_inv * Q_eps * G_inv) :=
            mul_le_mul hBound1 hBound2 (frobNorm_nonneg _) (frobNorm_nonneg _)
    _ = Complex.re (Matrix.trace (P_eps * Q_eps)) := hW_sq

/-- **Universal All-Dimension $\mathrm{PPT}^2$ CCNR Realignment Ceiling:**
For arbitrary finite index types `A`, `B`, `C` and any pair of bipartite PPT operators
`C_Phi : Matrix (A × B) (A × B) ℂ` and `C_Psi : Matrix (B × C) (B × C) ℂ`,
$$\|\mathcal{R}(C_{\Psi \circ \Phi})\|_* \le \operatorname{Re}\,\operatorname{Tr}(C_{\Psi \circ \Phi}).$$ -/
theorem ccnr_traceNorm_compChoi_le_trace
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (C_Phi : Matrix (A × B) (A × B) ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ)
    (hPhi : IsPPT C_Phi) (hPsi : IsPPT C_Psi) :
    traceNorm (realign (compChoi C_Phi C_Psi)) ≤
      Complex.re (Matrix.trace (compChoi C_Phi C_Psi)) := by
  let P₀ : Matrix B B ℂ := partialTraceLeft C_Phi
  let Q₀ : Matrix B B ℂ := (partialTraceRight C_Psi)ᵀ
  let L : ℝ := traceNorm (realign (compChoi C_Phi C_Psi))
  let R : ℝ := Complex.re (Matrix.trace (compChoi C_Phi C_Psi))
  let b : ℝ := Complex.re (Matrix.trace P₀) + Complex.re (Matrix.trace Q₀)
  let c : ℝ := Fintype.card B
  have hPoly : ∀ {ε : ℝ}, 0 < ε → L ≤ R + b * ε + c * ε ^ 2 := by
    intro ε hε
    have hReg := ccnr_traceNorm_compChoi_le_regularized C_Phi C_Psi hPhi hPsi hε
    have hExp :
        Matrix.trace ((P₀ + (ε : ℂ) • (1 : Matrix B B ℂ)) * (Q₀ + (ε : ℂ) • (1 : Matrix B B ℂ))) =
          Matrix.trace (P₀ * Q₀) + (ε : ℂ) * (Matrix.trace P₀ + Matrix.trace Q₀) +
            ((ε : ℂ) ^ 2) * Matrix.trace (1 : Matrix B B ℂ) := by
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, trace_add, trace_smul, smul_smul, smul_eq_mul]
      ring
    have hReExp :
        Complex.re (Matrix.trace
          ((P₀ + (ε : ℂ) • (1 : Matrix B B ℂ)) * (Q₀ + (ε : ℂ) • (1 : Matrix B B ℂ)))) =
            R + b * ε + c * ε ^ 2 := by
      rw [hExp]
      have hTr1 : Matrix.trace (1 : Matrix B B ℂ) = (Fintype.card B : ℂ) := by
        simp [Matrix.trace_one]
      have hR_eq : Complex.re (Matrix.trace (P₀ * Q₀)) = R :=
        (re_trace_compChoi C_Phi C_Psi).symm
      rw [hTr1]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, ← Complex.ofReal_pow, Complex.natCast_re, Complex.natCast_im, hR_eq]
      dsimp [b, c]
      ring
    exact le_trans hReg (le_of_eq hReExp)
  by_contra hNot
  have hNot' : R < L := lt_of_not_ge hNot
  let δ : ℝ := L - R
  have hδ_pos : 0 < δ := sub_pos.mpr hNot'
  let M : ℝ := |b| + |c| + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ |b| + |c| := add_nonneg (abs_nonneg b) (abs_nonneg c)
    linarith
  let ε : ℝ := min 1 (δ / (2 * M))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos (by linarith))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_le_div : ε ≤ δ / (2 * M) := min_le_right _ _
  have hEst := hPoly hε_pos
  have hb_le : b * ε ≤ |b| * ε := mul_le_mul_of_nonneg_right (le_abs_self b) (le_of_lt hε_pos)
  have hc_le : c * ε ^ 2 ≤ |c| * ε := by
    have hsq_le : ε ^ 2 ≤ ε := by
      nlinarith
    calc
      c * ε ^ 2 ≤ |c| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg ε)
      _ ≤ |c| * ε := mul_le_mul_of_nonneg_left hsq_le (abs_nonneg c)
  have hSum_le : b * ε + c * ε ^ 2 ≤ δ / 2 := by
    have h1 : (|b| + |c|) * ε < M * ε := by
      dsimp [M]; nlinarith
    have h2 : M * ε ≤ δ / 2 := by
      have h3 := mul_le_mul_of_nonneg_left hε_le_div (le_of_lt hM_pos)
      have hEq : M * (δ / (2 * M)) = δ / 2 := by
        field_simp [ne_of_gt hM_pos]
      linarith
    linarith
  dsimp [δ] at hSum_le
  linarith

/-- Normalized trace-positive CCNR realignment ceiling:
for any composed PPT Choi operator with positive trace,
$\|\mathcal{R}(C_{\Psi \circ \Phi})\|_* / \operatorname{Re}\,\operatorname{Tr}(C_{\Psi \circ \Phi}) \le 1$. -/
theorem ccnr_traceNorm_compChoi_div_trace_le_one
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (C_Phi : Matrix (A × B) (A × B) ℂ) (C_Psi : Matrix (B × C) (B × C) ℂ)
    (hPhi : IsPPT C_Phi) (hPsi : IsPPT C_Psi)
    (hTr : 0 < Complex.re (Matrix.trace (compChoi C_Phi C_Psi))) :
    traceNorm (realign (compChoi C_Phi C_Psi)) /
      Complex.re (Matrix.trace (compChoi C_Phi C_Psi)) ≤ 1 :=
  (div_le_one hTr).mpr (ccnr_traceNorm_compChoi_le_trace C_Phi C_Psi hPhi hPsi)

/-- Map-level CCNR realignment ceiling for arbitrary finite-dimensional PPT linear maps
$\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$ and $\Psi : M_B(\mathbb{C}) \to M_C(\mathbb{C})$ in
the `OpenQuantumProblem38` Choi convention. -/
theorem ccnr_traceNorm_choiMatrix_comp_le_trace
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (Φ : Operator A →ₗ[ℂ] Operator B) (Ψ : Operator B →ₗ[ℂ] Operator C)
    (hΦ : IsPPTMap Φ) (hΨ : IsPPTMap Ψ) :
    traceNorm (realign (choiMatrix (Ψ.comp Φ))) ≤
      Complex.re (Matrix.trace (choiMatrix (Ψ.comp Φ))) := by
  rw [choiMatrix_comp_eq_compChoi]
  exact ccnr_traceNorm_compChoi_le_trace (choiMatrix Φ) (choiMatrix Ψ) hΦ hΨ

/-- Normalized map-level CCNR realignment ceiling (`≤ 1`) for trace-positive PPT map compositions. -/
theorem ccnr_traceNorm_choiMatrix_comp_div_trace_le_one
    {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (Φ : Operator A →ₗ[ℂ] Operator B) (Ψ : Operator B →ₗ[ℂ] Operator C)
    (hΦ : IsPPTMap Φ) (hΨ : IsPPTMap Ψ)
    (hTr : 0 < Complex.re (Matrix.trace (choiMatrix (Ψ.comp Φ)))) :
    traceNorm (realign (choiMatrix (Ψ.comp Φ))) /
      Complex.re (Matrix.trace (choiMatrix (Ψ.comp Φ))) ≤ 1 :=
  (div_le_one hTr).mpr (ccnr_traceNorm_choiMatrix_comp_le_trace Φ Ψ hΦ hΨ)

end

end OQP38RealignmentCeiling
