import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutKernelWeight
import Papers.WP.Proof.Geometry.Bridge

/-! Signed geometric coefficients in the normalization of the positive convolution. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting

open WP.PositiveConvolution

variable {g : ℕ} {P : WP.PsiTheory}

def Scaled (g : ℕ) (P : WP.PsiTheory) : Prop :=
  ∀ k ≤ g, ∀ d : List ℕ,
    coeff k d.get = 4 ^ WP.deficit k d * WP.normalized P k d 0

theorem scaled_low (hg : g ≤ 1) (P : WP.PsiTheory) : Scaled g P := by
  intro k hk d
  simpa only [List.ofFn_get] using coeff_low P (hk.trans hg) d.get

theorem scaled_all (b : Descendant.PrimitiveBoundary) (g : ℕ) : Scaled g (actualPsiTheory b) := by
  intro k _ d
  let Q := actualPsiTheory b
  by_cases hs : WP.Stable k d.length
  · by_cases hd : d.sum ≤ WP.dimension k d.length
    · have hh : ∑ i, d.get i ≤ WP.dimension k d.length := by
        simpa only [← List.sum_ofFn,List.ofFn_get] using hd
      -- The actual intersection realization enters only in the supported degree range.
      have e : geometricBracket (cohomologyData k d.length) d.get =
          WP.mixedBracket Q k (List.ofFn d.get) :=
        WP.Geometry.geometricBracket_eq_model Q (geometricIntersection b) k _ d.get hs hh
      rw [coeff_scale,List.ofFn_get,WP.mixedBracket_eq_scaled_normalized_zero] at e
      apply mul_right_cancel₀ (show (4 : ℝ) ^ (∑ i, d.get i) ≠ 0 by positivity)
      have he : ∑ i, d.get i = d.sum := by rw [← List.sum_ofFn,List.ofFn_get]
      rw [e,he,mul_right_comm,← pow_add,WP.deficit,Nat.sub_add_cancel hd]
    rw [WP.normalized_excess _ _ _ _ (lt_of_not_ge hd)]
    simp [coeff,hd]
  rw [WP.normalized_unstable _ _ _ _ hs]
  simp [coeff,hs]

theorem signed_scale (h : Scaled g P) {k : ℕ} (hk : k ≤ g) (d : List ℤ) :
    entry k d = (4 : ℝ) ^ signedDeficit k d * WP.piSigned P k d 0 := by
  unfold entry WP.piSigned
  split
  next he =>
    rw [h k hk]
    let e := d.map Int.toNat
    by_cases hs : WP.Stable k e.length
    · by_cases hd : e.sum ≤ WP.dimension k e.length
      · have hh := signedDeficit_map_nat k e hs hd
        rw [show e.map Int.ofNat = d from WP.map_ofNat_toNat d he] at hh
        rw [hh,zpow_natCast]
      rw [WP.normalized_excess _ _ _ _ (lt_of_not_ge hd),mul_zero,mul_zero]
    rw [WP.normalized_unstable _ _ _ _ hs,mul_zero,mul_zero]
  exact (mul_zero _).symm

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
