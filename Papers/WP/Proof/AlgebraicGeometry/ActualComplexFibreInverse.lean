import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreOrientedLinear

/-! Local inverse coordinates for a submersion of real relative dimension two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch



variable {d e : ℕ} (h : e = d + 1)

variable {x : RealModel e} {f : RealModel e → RealModel d}

theorem extend_regular (hf : ContDiffAt ℝ 1 f x)
    (hs : Function.Surjective (fderiv ℝ f x)) :
    ∃ g : RealModel e → RealModel e, ContDiffAt ℝ 1 g x ∧
      0 < (fderiv ℝ g x).det ∧ ∀ y, projection h (g y) = f y := by
  let L := fderiv ℝ f x
  obtain ⟨A,ha,hA⟩ := positive_linear h L hs
  obtain ⟨I,hI⟩ := split_base h
  let g (y) := A y + I (f y - L y)
  have hd : HasFDerivAt f L x := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hg : HasFDerivAt g A x := by
    have hg' := A.hasFDerivAt (x := x) |>.add
      (I.hasFDerivAt.comp x (hd.sub L.hasFDerivAt))
    rw [sub_self,ContinuousLinearMap.comp_zero,add_zero] at hg'
    exact hg'
  refine ⟨g,A.contDiff.contDiffAt.add
    (I.contDiff.comp_contDiffAt x (hf.sub L.contDiff.contDiffAt)),hg.fderiv.symm ▸ ha,?_⟩
  intro y
  change projection h (_ + _) = f y
  rw [map_add,hA,hI,add_sub_cancel]

omit h in
theorem inverse_regular {g : RealModel e → RealModel e}
    (hg : ContDiffAt ℝ 1 g x) (hd : 0 < (fderiv ℝ g x).det) :
    ∃ p : OpenPartialHomeomorph (RealModel e) (RealModel e),
      (⇑p = g) ∧ x ∈ p.source ∧
      ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℝ p.symm y ∧ 0 < (fderiv ℝ p.symm y).det := by
  let A := (fderiv ℝ g x).toContinuousLinearEquivOfDetNeZero hd.ne'
  have ha : HasFDerivAt g (A : RealModel e →L[ℝ] RealModel e) x :=
    (hg.differentiableAt one_ne_zero).hasFDerivAt
  let p := hg.toOpenPartialHomeomorph g ha one_ne_zero
  have hx : x ∈ p.source := hg.mem_toOpenPartialHomeomorph_source ha one_ne_zero
  have hc : ContDiffAt ℝ 1 p.symm (g x) := hg.to_localInverse ha one_ne_zero
  have hi : HasFDerivAt (⇑p.symm) (A.symm : RealModel e →L[ℝ] RealModel e) (g x) :=
    p.hasFDerivAt_symm (p.map_source hx) (by
      rw [show p.symm (g x) = x from p.left_inv hx]; exact ha)
  have hp : 0 < (fderiv ℝ p.symm (g x)).det := by
    rw [hi.fderiv]
    change 0 < LinearMap.det (A.toLinearEquiv.symm : RealModel e →ₗ[ℝ] RealModel e)
    rw [LinearEquiv.det_coe_symm]
    exact inv_pos.mpr hd
  refine ⟨p,rfl,hx,?_⟩
  have he : ContinuousAt (fun y => (fderiv ℝ p.symm y).det) (g x) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hc.continuousAt_fderiv one_ne_zero)
  filter_upwards [hc.eventually (by simp),he.eventually (lt_mem_nhds hp)] with y hy hy'
  exact ⟨hy.differentiableAt one_ne_zero,hy'⟩
end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
