import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The finite Gaussian covariance of the original duration-one contour code.
At each height threshold the surviving finite times form classes, which give
a Gram matrix. Integrating the threshold matrices gives the original kernel. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace WP.V5.Brownian.TangentCoding

private def thresholdMatrix {ι : Type*} (A : Matrix ι ι ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => (Icc 0 (A i j)).indicator (fun _ => (1 : ℝ)) r)

private theorem thresholdMatrix_posSemidef {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (hSymm : ∀ i j, A i j = A j i)
    (hMin : ∀ i j k, min (A i j) (A j k) ≤ A i k) (r : ℝ) :
    (thresholdMatrix A r).PosSemidef := by
  classical
  let active (i j : ι) : Prop := r ∈ Icc 0 (A i j)
  have hSym (i j : ι) : active i j → active j i := by
    dsimp only [active]
    rw [hSymm i j]
    exact id
  have hTrans (i j k : ι) (hij : active i j) (hjk : active j k) : active i k :=
    ⟨hij.1, (le_min hij.2 hjk.2).trans (hMin i j k)⟩
  let members (i : ι) := Finset.univ.filter (active i)
  have hm (i j : ι) : j ∈ members i ↔ active i j := by simp [members]
  let v (i : ι) : EuclideanSpace ℝ ι :=
    if hi : (members i).Nonempty then EuclideanSpace.single ((members i).min' hi) 1 else 0
  suffices h : thresholdMatrix A r = Matrix.gram ℝ v by
    rw [h]
    exact Matrix.posSemidef_gram ℝ v
  ext i j
  change (Icc 0 (A i j)).indicator (fun _ => (1 : ℝ)) r = ⟪v i, v j⟫_ℝ
  by_cases hij : active i j
  · have hMembers : members i = members j := by
      ext k
      simp only [hm]
      exact ⟨hTrans j i k (hSym i j hij), hTrans i j k hij⟩
    have hi : (members i).Nonempty := ⟨j, (hm i j).mpr hij⟩
    let x := (members i).min' hi
    have hvi : v i = EuclideanSpace.single x 1 := by simp [v, hi, x]
    have hvj : v j = EuclideanSpace.single x 1 := by
      unfold v
      rw [← hMembers, dite_eq_left hi]
    rw [indicator_of_mem hij, hvi, hvj]
    simp
  · rw [indicator_of_notMem hij]
    by_cases hi : (members i).Nonempty
    · by_cases hj : (members j).Nonempty
      · have hDistinct : (members i).min' hi ≠ (members j).min' hj := by
          intro hEq
          let k := (members i).min' hi
          have hik : active i k := (hm i k).mp (Finset.min'_mem _ _)
          have hjk : active j k := by
            apply (hm j k).mp
            change (members i).min' hi ∈ members j
            rw [hEq]
            exact Finset.min'_mem (members j) hj
          exact hij (hTrans i k j hik (hSym j k hjk))
        simp [v, hi, hj, EuclideanSpace.inner_single_left, hDistinct]
      · simp [v, hi, hj]
    · simp [v, hi]

private theorem threshold_integral {ι : Type*} (A : Matrix ι ι ℝ)
    (hNonnegative : ∀ i j, 0 ≤ A i j) (i j : ι) :
    (∫ r : ℝ, thresholdMatrix A r i j) = A i j := by
  change (∫ r : ℝ, (Icc 0 (A i j)).indicator (fun _ => (1 : ℝ)) r) = _
  rw [integral_indicator measurableSet_Icc, integral_const]
  simp [Real.volume_real_Icc, hNonnegative i j]

/-- A nonnegative symmetric matrix whose threshold relations are transitive
is a covariance matrix. -/
theorem covarianceMatrix_posSemidef_of_min {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix ι ι ℝ) (hNonnegative : ∀ i j, 0 ≤ A i j)
    (hSymm : ∀ i j, A i j = A j i)
    (hMin : ∀ i j k, min (A i j) (A j k) ≤ A i k) : A.PosSemidef := by
  classical
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · ext i j
    simpa only [Matrix.conjTranspose_apply, star_trivial] using hSymm j i
  · intro x
    let term (i j : ι) (r : ℝ) := x i * thresholdMatrix A r i j * x j
    have hTerm (i j : ι) : Integrable (term i j) := by
      have h0 : Integrable (fun r : ℝ => (Icc 0 (A i j)).indicator (fun _ => (1 : ℝ)) r) := by
        rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const isCompact_Icc.measure_ne_top
      exact (h0.const_mul (x i)).mul_const (x j)
    have hInt (i j : ι) : (∫ r : ℝ, term i j r) = x i * A i j * x j := by
      unfold term
      rw [integral_mul_const, integral_const_mul, threshold_integral A hNonnegative i j]
    have hPoint (r : ℝ) : 0 ≤ ∑ i, ∑ j, term i j r := by
      have h := (thresholdMatrix_posSemidef A hSymm hMin r).dotProduct_mulVec_nonneg x
      simpa only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc, term] using h
    have hIntegral : (∫ r : ℝ, ∑ i, ∑ j, term i j r) = ∑ i, ∑ j, x i * A i j * x j := by
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hTerm i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum Finset.univ (fun j _ => hTerm i j)]
      exact Finset.sum_congr rfl (fun j _ => hInt i j)
    have h := integral_nonneg_of_ae (ae_of_all (volume : Measure ℝ) hPoint)
    rw [hIntegral] at h
    simpa only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum, mul_assoc] using h

/-- The Gaussian head of the finite Brownian snake uses this covariance on
any finite set of times in the original duration interval. -/
def finiteSnakeCovariance (e : C(ℝ, ℝ)) {T : ℝ} (J : Finset (Icc 0 T)) : Matrix J J ℝ :=
  Matrix.of (fun i j => finiteLifetimeCovariance e (i.val : ℝ) (j.val : ℝ))

theorem finiteSnakeCovariance_posSemidef {T : ℝ} (e : C(ℝ, ℝ))
    (he : ∀ t ∈ Icc 0 T, 0 ≤ e t) (J : Finset (Icc 0 T)) :
    (finiteSnakeCovariance e J).PosSemidef := by
  apply covarianceMatrix_posSemidef_of_min
  · intro i j
    change 0 ≤ sInf (e '' uIcc (i.val : ℝ) (j.val : ℝ))
    refine le_csInf (nonempty_uIcc.image e) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact he x (uIcc_subset_Icc i.val.property j.val.property hx)
  · intro i j
    change sInf (e '' uIcc (i.val : ℝ) (j.val : ℝ)) = sInf (e '' uIcc (j.val : ℝ) (i.val : ℝ))
    rw [uIcc_comm]
  · intro i j k
    change min (sInf (e '' uIcc (i.val : ℝ) (j.val : ℝ)))
      (sInf (e '' uIcc (j.val : ℝ) (k.val : ℝ))) ≤ sInf (e '' uIcc (i.val : ℝ) (k.val : ℝ))
    refine le_csInf (nonempty_uIcc.image e) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases (uIcc_subset_uIcc_union_uIcc (b := (j.val : ℝ)) hx) with h | h
    · exact (min_le_left _ _).trans (csInf_le (isCompact_uIcc.image e.continuous).bddBelow ⟨x,h,rfl⟩)
    · exact (min_le_right _ _).trans (csInf_le (isCompact_uIcc.image e.continuous).bddBelow ⟨x,h,rfl⟩)

end WP.V5.Brownian.TangentCoding
