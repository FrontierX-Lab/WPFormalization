import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspComparison

/-! Local lifts of the punctured curve suffice. No single-valued map on a punctured disk is used. -/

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

variable {X : Type} {L H : Model d × ℂ → X} {Γ : Model d → Set SL₂}
  {Λ : Model d → X → Set ℂ} {f g : Model d × ℂ → ℝ}

def SingleOrbit (Γ : Model d → Set SL₂) (Λ : Model d → X → Set ℂ) (x : Model d) : Prop :=
  (Γ x).Countable ∧ ∀ s, ∀ z ∈ Λ x s, ∀ w ∈ Λ x s, ∃ P ∈ Γ x, z = mobiusComplex P w

def LocalLift (Λ : Model d → X → Set ℂ) (L : Model d × ℂ → X)
    (f : Model d × ℂ → ℝ) (u : Model d × ℂ) : Prop :=
  ∃ a, f =ᶠ[𝓝 u] poincareLog a ∧ ∀ᶠ y in 𝓝 u, RegularMap a y ∧ a y ∈ Λ y.1 (L y)

theorem LocalLift.regular (h : LocalLift Λ L f u) : RegularDensity f u := by
  obtain ⟨a, he, ha⟩ := h
  exact ⟨a, ha.mono fun _ hp => hp.1, he⟩

theorem local_density (hfst : ∀ y, (F y).1 = y.1) (hf : AnalyticAt ℂ F u)
    (ho : ∀ᶠ x in 𝓝 u.1, SingleOrbit Γ Λ x)
    (hl : H ∘ F =ᶠ[𝓝 u] L) (ha : LocalLift Λ L f u) (hb : LocalLift Λ H g (F u)) :
    Real.exp (f u) = Real.exp (g (F u)) * Complex.normSq (fibreDerivative F u) := by
  obtain ⟨a, he, ht⟩ := ha
  obtain ⟨b, he', ht'⟩ := hb
  have hm := hf.continuousAt.tendsto
  have hw : ∀ᶠ y in 𝓝 u, RegularMap a y ∧ RegularMap b (F y) ∧ AnalyticAt ℂ F y ∧
      ∃ P ∈ Γ y.1, a y = mobiusComplex P (b (F y)) := by
    filter_upwards [hl, (continuous_fst.tendsto u).eventually ho, ht, hm.eventually ht',
      hf.eventually_analyticAt] with y hy ho' hy₁ hy₂ hF
    refine ⟨hy₁.1, hy₂.1, hF, ho'.2 (L y) _ hy₁.2 _ ?_⟩
    rw [← hy, ← hfst y]
    exact hy₂.2
  have hu : Tendsto (fun z => (u.1, z)) (𝓝 u.2) (𝓝 u) :=
    (continuous_const.prodMk continuous_id).tendsto _
  obtain ⟨P, hP⟩ := orbit_germ (a := a) (b := b) (u := u) ho.self_of_nhds.1 hfst (hu.eventually hw)
  rw [he.self_of_nhds, he'.self_of_nhds]
  exact metric_covariance P ht.self_of_nhds.1.pull ht'.self_of_nhds.1.pull (derivative_fibre hf) hP

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
