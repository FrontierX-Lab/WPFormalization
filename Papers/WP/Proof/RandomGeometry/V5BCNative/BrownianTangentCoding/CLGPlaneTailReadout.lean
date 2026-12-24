import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGLifetimeReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWiener

/-! The two nonnegative-time radial Wiener infima are the actual exterior
minimum of the original two-sided lifetime. -/

noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace WP.V5.Brownian.TangentCoding

private theorem planeRadialWiener_image_right (B : RadialWienerCoordinates × RadialWienerCoordinates)
    (a : ℝ≥0) :
    (planeRadialWiener B : ℝ → ℝ) '' Ici (a:ℝ) =
      (radialWiener B.1 : ℝ≥0 → ℝ) '' Ici a := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht0 : 0 ≤ t := a.prop.trans ht
    refine ⟨t.toNNReal, ?_, (planeRadialWiener_right B ht0).symm⟩
    change a ≤ t.toNNReal
    exact NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal _ ht0])
  · rintro ⟨t,ht,rfl⟩
    refine ⟨(t:ℝ), NNReal.coe_le_coe.mpr ht, ?_⟩
    simpa only [Real.toNNReal_coe] using (planeRadialWiener_right B (t := (t:ℝ)) t.prop)

private theorem planeRadialWiener_image_left (B : RadialWienerCoordinates × RadialWienerCoordinates)
    (b : ℝ≥0) :
    (planeRadialWiener B : ℝ → ℝ) '' Iic (-(b:ℝ)) =
      (radialWiener B.2 : ℝ≥0 → ℝ) '' Ici b := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht0 : t ≤ 0 := ht.trans (neg_nonpos.mpr b.prop)
    refine ⟨(-t).toNNReal, ?_, (planeRadialWiener_left B ht0).symm⟩
    change b ≤ (-t).toNNReal
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (neg_nonneg.mpr ht0)]
    have ht' : t ≤ -(b:ℝ) := ht
    linarith only [ht']
  · rintro ⟨t,ht,rfl⟩
    refine ⟨-(t:ℝ), neg_le_neg (NNReal.coe_le_coe.mpr ht), ?_⟩
    simpa only [neg_neg, Real.toNNReal_coe] using
      (planeRadialWiener_left B (t := -(t:ℝ)) (neg_nonpos.mpr t.prop))

private theorem sInf_radialWiener_tail_union
    (B C : RadialWienerCoordinates) (a b : ℝ≥0) :
    sInf (radialWiener B '' Ici a ∪ radialWiener C '' Ici b) =
      min (sInf (radialWiener B '' Ici a)) (sInf (radialWiener C '' Ici b)) := by
  let E : Set ℝ := radialWiener B '' Ici a
  let F : Set ℝ := radialWiener C '' Ici b
  have hE : E.Nonempty := ⟨radialWiener B a,a,self_mem_Ici,rfl⟩
  have hF : F.Nonempty := ⟨radialWiener C b,b,self_mem_Ici,rfl⟩
  have hEB : BddBelow E := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact radialWiener_nonneg B t
  have hFB : BddBelow F := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact radialWiener_nonneg C t
  change sInf (E ∪ F) = min (sInf E) (sInf F)
  have hB := hEB.union hFB
  apply le_antisymm
  · exact le_min (csInf_le_csInf hB hE subset_union_left) (csInf_le_csInf hB hF subset_union_right)
  · apply le_csInf (hE.mono subset_union_left)
    intro z hz
    rcases hz with hz | hz
    · exact (min_le_left _ _).trans (csInf_le hEB hz)
    · exact (min_le_right _ _).trans (csInf_le hFB hz)

/-- On each original two-branch Wiener sample, the physical exterior
minimum is the smaller of the two exact radial tails. -/
theorem clgPlaneRadialWiener_tailMinimum_eq
    (B : RadialWienerCoordinates × RadialWienerCoordinates) (a b : ℝ≥0) :
    sInf ((planeRadialWiener B : ℝ → ℝ) '' (Iic (-(b:ℝ)) ∪ Ici (a:ℝ))) =
      min (sInf (radialWiener B.1 '' Ici a)) (sInf (radialWiener B.2 '' Ici b)) := by
  rw [image_union, planeRadialWiener_image_right B a, planeRadialWiener_image_left B b,
    sInf_radialWiener_tail_union B.2 B.1 b a, min_comm]

/-- The same literal equality at the canonical CLG triplet on every
transient two-sided Wiener path. -/
theorem clgPlaneLifetimeReadout_tailMinimum_eq
    (B : RadialWienerCoordinates × RadialWienerCoordinates) (a b : ℝ≥0)
    (ha : 0 < a) (hb : 0 < b) (X : PlaneSnakeTransientLifetime)
    (hX : X.val.val = planeRadialWiener B) :
    (clgPlaneLifetimeReadout (a:ℝ) (b:ℝ) X).2.2 =
      min (sInf (radialWiener B.1 '' Ici a)) (sInf (radialWiener B.2 '' Ici b)) := by
  rw [clgPlaneLifetimeReadout_minimum _ _ (by exact_mod_cast ha) (by exact_mod_cast hb), hX]
  exact clgPlaneRadialWiener_tailMinimum_eq B a b

end WP.V5.Brownian.TangentCoding
