import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePull

/-! Pulling the nine arrows back along a holomorphic change of complex parameters. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open ComplexEtale

variable {V U : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] [NormedAddCommGroup U] [NormedSpace ℂ U] {u : U} {φ : U → V}

private theorem reparametrize {S : AlgebraicGeometry.Scheme.{0}} {a : V → Point S}
    (ha : AnalyticPoints a (φ u)) (h : AnalyticAt ℂ φ u) :
    AnalyticPoints (a ∘ φ) u := by
  have ht : ∀ᶠ y in 𝓝 (φ u), ∀ t, AnalyticAt ℂ (fun x => complexPointEval (a x) t) y := ha
  unfold AnalyticPoints RegularNear
  filter_upwards [h.continuousAt.eventually ht,h.eventually_analyticAt] with y hy hφ
  exact fun t => (hy t).comp hφ

def Patch.pull (a : Patch (φ u)) (h : AnalyticAt ℂ φ u) : Patch u where
  i := a.i
  x := a.x
  param := a.param ∘ φ
  regular := reparametrize a.regular h

def Arrow.pull {a b : Patch (φ u)} (f : Arrow a b) (h : AnalyticAt ℂ φ u) :
    Arrow (a.pull h) (b.pull h) where
  branch := f.branch ∘ φ
  target := h.continuousAt.eventually f.target
  lift := {
    at_center := rfl
    projects := h.continuousAt.eventually f.lift.projects
    analytic := reparametrize f.lift.analytic h
    unique := by
      intro Y l p c hp ht he
      exact f.lift.unique (p := φ ∘ p) (h.continuousAt.tendsto.comp hp) ht he }

variable {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Patch (φ u)}
    (f₁ : Arrow x₀ x₁) (f₂ : Arrow x₁ x₂) (f₃ : Arrow x₂ x₃)
    (f₄ : Arrow x₃ x₄) (f₅ : Arrow x₄ x₅) (f₆ : Arrow x₅ x₆)
    (f₇ : Arrow x₆ x₇) (f₈ : Arrow x₇ x₈) (f₉ : Arrow x₈ x₉)


theorem traceNine_pull (h : AnalyticAt ℂ φ u) :
    restrict (fderiv ℂ φ u) (traceNine f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉) =
      traceNine (f₁.pull h) (f₂.pull h) (f₃.pull h) (f₄.pull h) (f₅.pull h)
        (f₆.pull h) (f₇.pull h) (f₈.pull h) (f₉.pull h) :=
  cup_pull h [f₁.gauge,f₂.gauge,f₃.gauge,f₄.gauge,f₅.gauge,f₆.gauge,
    f₇.gauge,f₈.gauge,f₉.gauge]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
