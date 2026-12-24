import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEquivalence
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutExtraction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberVolume

/-! Masking cusp coordinates retains precisely a face of the coefficient array. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open Leading Cutting

variable {n : ℕ}

def face (d : Fin n → ℕ) (L : Fin n → ℝ) (i : Fin n) := if d i = 0 then 0 else L i

def term (e : Fin n → ℕ) (L : Fin n → ℝ) :=
  ∏ i, L i ^ (2 * e i) / ((4 : ℝ) ^ e i * (2 * e i + 1).factorial)

def keep (d : Fin n → ℕ) (A : (Fin n → ℕ) → ℝ) (e : Fin n → ℕ) :=
  if ∀ i, d i = 0 → e i = 0 then A e else 0

theorem masked_term (d : Fin n → ℕ) (A : (Fin n → ℕ) → ℝ)
    (e : Fin n → ℕ) (L : Fin n → ℝ) :
    A e * term e (face d L) = keep d A e * term e L := by
  unfold keep
  split
  next h =>
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : d i = 0
    · simp [h i hi]
    simp [face,hi]
  next h =>
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    have hz : term e (face d L) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [face,hi,he]
    simp [hz]

def blockSum (I : Finset (Fin n → ℕ)) (A : (Fin n → ℕ) → ℝ) (L : List ℝ) :=
  ∑ e ∈ I, A e / 4 ^ (∑ i, e i) * block (List.ofFn e) L

theorem block_sum (I : Finset (Fin n → ℕ)) (A : (Fin n → ℕ) → ℝ) (L : Fin n → ℝ) :
    blockSum I A (List.ofFn L) = (∏ i, L i) * ∑ e ∈ I, A e * term e L := by
  rw [blockSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← oddProduct_block,← weighted_monomial,term]
  field_simp

theorem extract_blockSum (d : List ℕ) (I : Finset (Fin d.length → ℕ)) (h : d.get ∈ I)
    (A : (Fin d.length → ℕ) → ℝ) :
    extract d (blockSum I A) = A d.get / 4 ^ (∑ i, d.get i) := by
  let f (e : Fin d.length → ℕ) := fun L => A e / 4 ^ (∑ i, e i) * block (List.ofFn e) L
  unfold blockSum
  rw [extract_sum d I f, Finset.sum_eq_single_of_mem d.get h]
  · simp [f,extract_const,extract_block d d rfl]
  intro e _ he
  simp [f,extract_const,extract_divided,he]

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
