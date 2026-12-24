import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingAffine

/-! Rescaling at a differentiability point gives an isotopy to the tangent action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local.FN
open scoped unitInterval

def shrink (f : ℂ ≃ₜ ℂ) (t : I) : ℂ ≃ₜ ℂ :=
  if h : (t.val : ℂ) = 0 then Homeomorph.refl ℂ else
    let a := Homeomorph.mulLeft₀ (t.val : ℂ) h
    a.trans (f.trans a.symm)

theorem shrink_symm (f : ℂ ≃ₜ ℂ) (t : I) : (shrink f t).symm = shrink f.symm t := by
  by_cases h : (t.val : ℂ) = 0
  · simp [shrink, h]
  simp only [shrink, dite_eq_right h]
  rfl

theorem shrink_continuous (f : ℂ ≃ₜ ℂ) (hf : f 0 = 0) (hd : HasDerivAt f 1 0) :
    Continuous (fun x : I × ℂ => shrink f x.1 x.2) := by
  have hs : Continuous (dslope f 0) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases h : z = 0
    · subst z
      exact continuousAt_dslope_same.mpr hd.differentiableAt
    exact (continuousAt_dslope_of_ne h).mpr f.continuous.continuousAt
  have ht : Continuous (fun x : I × ℂ => (x.1.val : ℂ) * x.2) :=
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul continuous_snd
  apply ((hs.comp ht).mul continuous_snd).congr
  rintro ⟨t, z⟩
  change dslope f 0 ((t.val : ℂ) * z) * z = shrink f t z
  by_cases h : (t.val : ℂ) = 0
  · rw [shrink, dite_eq_left h, h, zero_mul, dslope_same, hd.deriv, one_mul]
    rfl
  rw [shrink, dite_eq_right h]
  change _ = (t.val : ℂ)⁻¹ * f ((t.val : ℂ) * z)
  apply mul_left_cancel₀ h
  rw [mul_inv_cancel_left₀ h, ← sub_smul_dslope_of_zero hf ((t.val : ℂ) * z), smul_eq_mul]
  ring

theorem shrink_origin (f : ℂ ≃ₜ ℂ) : shrink f 0 = Homeomorph.refl ℂ := by simp [shrink]

theorem shrink_finish (f : ℂ ≃ₜ ℂ) : shrink f 1 = f := by
  apply Homeomorph.ext
  intro z
  rw [shrink, dite_eq_right (by simp)]
  change (↑(1 : I).val : ℂ)⁻¹ * f ((↑(1 : I).val : ℂ) * z) = _
  simp

theorem isotopy_of_coordinate (H : ℍ ≃ₜ ℂ) (f : ℂ ≃ₜ ℂ)
    (G : I → (ℂ ≃ₜ ℂ)) (h₀ : G 0 = Homeomorph.refl ℂ) (h₁ : G 1 = f)
    (h : Continuous (fun z : I × ℂ => G z.1 z.2))
    (k : Continuous (fun z : I × ℂ => (G z.1).symm z.2)) :
    IsotopicToIdentity (H.trans (f.trans H.symm)) := by
  refine ⟨fun t => H.trans ((G t).trans H.symm), ?_, ?_, ?_, ?_⟩
  · change H.trans ((G 0).trans H.symm) = _
    rw [h₀]
    exact Homeomorph.ext fun x => H.symm_apply_apply x
  · change H.trans ((G 1).trans H.symm) = _
    rw [h₁]
  · exact H.symm.continuous.comp (h.comp (continuous_fst.prodMk (H.continuous.comp continuous_snd)))
  · exact H.symm.continuous.comp (k.comp (continuous_fst.prodMk (H.continuous.comp continuous_snd)))

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
