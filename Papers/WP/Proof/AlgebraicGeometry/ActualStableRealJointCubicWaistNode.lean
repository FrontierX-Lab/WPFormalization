import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductCoordinate

/-! A section of a relative curve makes the projection a submersion along its image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Transverse

variable {d : ℕ} {f : Model (d + 1) → Model d} {s : Model d → Model (d + 1)}
    {x : Model d} {z : Model (d + 1)}

theorem section_inverse (hf : AnalyticAt ℂ f z) (hs : AnalyticAt ℂ s x)
    (hz : s x = z) (he : f ∘ s =ᶠ[𝓝 x] id) :
    ∃ p : OpenPartialHomeomorph (Model (d + 1)) (Model d × ℂ),
      (∀ a, (p a).1 = f a) ∧ p z = (x, 0) ∧ z ∈ p.source ∧
      AnalyticAt ℂ p z ∧ AnalyticAt ℂ p.symm (x, 0) := by
  subst z
  let L := fderiv ℂ f (s x)
  have hL : Function.Surjective L := by
    have hh := (hf.differentiableAt.hasFDerivAt.comp x hs.differentiableAt.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq he)
    exact fun v => ⟨fderiv ℂ s x v,congrArg (fun a => a v) hh⟩
  have hn : ¬ Function.Injective L := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hi
    simp [Model] at hd
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨a,b,hab,hne⟩ := hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  let c : Model (d + 1) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let r := fun y => c y - c (s x)
  have hr : AnalyticAt ℂ r (s x) := (c.analyticAt _).sub analyticAt_const
  have hv : L (a - b) = 0 := by rw [map_sub,hab,sub_self]
  have hw : fderiv ℂ r (s x) (a - b) ≠ 0 := by
    have hd : HasFDerivAt r c (s x) := c.hasFDerivAt.sub_const _
    rw [hd.fderiv,map_sub]
    exact sub_ne_zero.mpr hj
  obtain ⟨p,hp,hz,ha⟩ := pair_inverse rfl hf hr hL (a - b) hv hw
  have h₀ : (f (s x), r (s x)) = (x, 0) := Prod.ext he.eq_of_nhds (sub_self _)
  rw [h₀] at ha
  refine ⟨p,?_,?_,hz,?_,ha⟩
  · rw [hp]
    exact fun _ => rfl
  · rw [hp]
    exact h₀
  rw [hp]
  exact hf.prod hr

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Transverse
