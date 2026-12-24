import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductCoordinate

/-! A local vertical frame with unit collision derivative throughout a product neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Transverse

variable {d e : ℕ} {f : Model e → Model d} {r : Model e → ℂ} {z : Model e}

theorem pair_frame (he : e = d + 1)
    (hf : AnalyticAt ℂ f z) (hr : AnalyticAt ℂ r z)
    (hs : Function.Surjective (fderiv ℂ f z))
    (v : Model e) (hv : fderiv ℂ f z v = 0) (hw : fderiv ℂ r z v ≠ 0) :
    ∃ Y : Model e → Model e, AnalyticAt ℂ Y z ∧
      ∀ᶠ x in 𝓝 z, fderiv ℂ f x (Y x) = 0 ∧ fderiv ℂ r x (Y x) = 1 ∧
        ∀ u, fderiv ℂ f x u = 0 → u = fderiv ℂ r x u • Y x := by
  obtain ⟨p,hp,hz,ha⟩ := pair_inverse he hf hr hs v hv hw
  have ha' : AnalyticAt ℂ p.symm (p z) := by rwa [hp]
  have hq : AnalyticAt ℂ p z := by rw [hp]; exact hf.prod hr
  let e₁ : Model d × ℂ := (0,1)
  let Y := fun x => fderiv ℂ p.symm (p x) e₁
  let A := ContinuousLinearMap.apply ℂ (Model e) e₁
  refine ⟨Y,(A.analyticAt _).comp (ha'.fderiv.comp hq),?_⟩
  filter_upwards [p.open_source.mem_nhds hz,hq.continuousAt.eventually ha'.eventually_analyticAt,
    hf.eventually_analyticAt,hr.eventually_analyticAt] with x hx h₁ h₂ h₃
  have hL := h₂.differentiableAt.hasFDerivAt.prodMk h₃.differentiableAt.hasFDerivAt
  rw [← hp] at hL
  have hR := h₁.differentiableAt.hasFDerivAt
  have hi : p.symm ∘ p =ᶠ[𝓝 x] id :=
    (p.open_source.eventually_mem hx).mono fun y hy => p.left_inv hy
  have hj : p ∘ p.symm =ᶠ[𝓝 (p x)] id :=
    (p.open_target.eventually_mem (p.map_source hx)).mono fun y hy => p.right_inv hy
  have hI := (hR.comp x hL).unique ((hasFDerivAt_id _).congr_of_eventuallyEq hi)
  have hL' : HasFDerivAt (⇑p) ((fderiv ℂ f x).prod (fderiv ℂ r x)) (p.symm (p x)) :=
    by rwa [p.left_inv hx]
  have hJ := congrArg (fun a => a e₁)
    ((hL'.comp (p x) hR).unique ((hasFDerivAt_id _).congr_of_eventuallyEq hj))
  refine ⟨congrArg Prod.fst hJ,congrArg Prod.snd hJ,fun u hu => ?_⟩
  have hh : (fderiv ℂ f x u, fderiv ℂ r x u) = fderiv ℂ r x u • e₁ := by simp [e₁,hu]
  have hh' : fderiv ℂ p.symm (p x) (fderiv ℂ f x u, fderiv ℂ r x u) = u :=
    congrArg (fun a => a u) hI
  rw [hh,map_smul] at hh'
  exact hh'.symm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Transverse
