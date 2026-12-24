import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCountableGerm

/-! Recover the analytic transition and its derivative from a countable orbit identification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Spectral.FilledWeightCocycle
variable {d : ℕ} {u : Model d × ℂ} {a b : Model d × ℂ → ℂ}
    {F : Model d × ℂ → Model d × ℂ}

def fibreDerivative (F : Model d × ℂ → Model d × ℂ) (y : Model d × ℂ) :=
  (fderiv ℂ F y (0, 1)).2

theorem derivative_analytic (h : AnalyticAt ℂ F u) :
    AnalyticAt ℂ (fibreDerivative F) u := by
  let A : ((Model d × ℂ) →L[ℂ] (Model d × ℂ)) →L[ℂ] (Model d × ℂ) :=
    ContinuousLinearMap.apply ℂ (Model d × ℂ) (0, 1)
  exact ((ContinuousLinearMap.snd ℂ (Model d) ℂ).analyticAt _).comp
    ((A.analyticAt _).comp h.fderiv)

theorem derivative_fibre (h : AnalyticAt ℂ F u) :
    HasDerivAt (fibreMap (Prod.snd ∘ F) u) (fibreDerivative F u) u.2 := by
  have h₁ := h.differentiableAt.hasFDerivAt.snd
  have h₂ := (hasDerivAt_const u.2 u.1).prodMk (hasDerivAt_id' u.2)
  exact h₁.comp_hasDerivAt (f := fun z => (u.1, z)) u.2 h₂

theorem orbit_germ {Γ : Set SL₂} (hc : Γ.Countable)
    (hfst : ∀ y, (F y).1 = y.1)
    (h : ∀ᶠ z in 𝓝 u.2, let y := (u.1, z)
      RegularMap a y ∧ RegularMap b (F y) ∧ AnalyticAt ℂ F y ∧
      ∃ P ∈ Γ, a y = mobiusComplex P (b (F y))) :
    ∃ P : SL₂, fibreMap a u =ᶠ[𝓝 u.2]
      mobiusComplex P ∘ fibreMap b (F u) ∘ fibreMap (Prod.snd ∘ F) u := by
  let _ := hc.to_subtype
  let r := fibreMap (Prod.snd ∘ F) u
  let f (P : Γ) := mobiusComplex P.val ∘ fibreMap b (F u) ∘ r
  have hv (z : ℂ) : (F (u.1, z)).1 = (F u).1 := by rw [hfst, hfst]
  have he (z : ℂ) : fibreMap b (F u) (r z) = b (F (u.1, z)) := by
    unfold fibreMap
    rw [← hv z]
    rfl
  have ht : ∀ᶠ z in 𝓝 u.2, DifferentiableAt ℂ (fibreMap a u) z ∧
      (∀ P, DifferentiableAt ℂ (f P) z) ∧ ∃ P, fibreMap a u z = f P z := by
    filter_upwards [h] with z hz
    obtain ⟨ha, hb, hd, P, hp, hP⟩ := hz
    refine ⟨ha.2.2.1, ?_, ⟨P, hp⟩, ?_⟩
    · intro T
      have hg : DifferentiableAt ℂ (fibreMap b (F u)) (r z) := by
        have hb' := hb.2.2.1
        unfold fibreMap at hb'
        rw [hv z] at hb'
        exact hb'
      have hp' : 0 < (fibreMap b (F u) (r z)).im := (he z).symm ▸ hb.2.1
      exact (mobius_derivative T.val hp').1.comp z
        (hg.comp z (show DifferentiableAt ℂ r z from (derivative_fibre hd).differentiableAt))
    · unfold f
      rw [Function.comp_apply, Function.comp_apply, he]
      exact hP
  obtain ⟨P, hP⟩ := countable_germ ht
  exact ⟨P.val, hP⟩

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
