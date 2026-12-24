import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEtaleBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFiniteComparisonLimits

/-! The regular-value filter and analytic continuation of its affine sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

variable {R T : Scheme.{0}} {I : Type} {L : Filter I}

def around (x : Point R) : Filter (Point R) :=
  comap complexPointEval (𝓝 (complexPointEval x))

theorem tendsto_around {a : I → Point R} {x : Point R} :
    Tendsto a L (around x) ↔ PointLimit a L x := by
  rw [around,tendsto_comap_iff,tendsto_eval]
  rfl

theorem point_self (x : Point R) : PointLimit id (around x) x :=
  tendsto_around.mp tendsto_id

theorem near_near {p : Point R → Prop} {x : Point R}
    (h : ∀ᶠ y in around x, p y) : ∀ᶠ y in around x, ∀ᶠ z in around y, p z := by
  let : TopologicalSpace (Point R) := TopologicalSpace.induced complexPointEval inferInstance
  have he (a : Point R) : around a = 𝓝 a := (nhds_induced complexPointEval a).symm
  simp only [he] at h ⊢
  exact h.eventually_nhds

theorem analytic_section [IsAffine R] [IsAffine T] (p : T ⟶ R) [Etale p]
    (B : Point R → Point T) (x : Point R) (hc : PointLimit B (around x) (B x))
    (he : ∀ᶠ y in around x, B y ≫ p = y) (a : ℂ → Point R) (z : ℂ)
    (hx : a z = x) (ha : AnalyticPoints a z) : AnalyticPoints (B ∘ a) z := by
  subst x
  have ht : Tendsto a (𝓝 z) (around (a z)) :=
    tendsto_around.mpr fun r => (ha.self_of_nhds r).continuousAt
  have h := ht.eventually he
  obtain ⟨b,hb⟩ := affine_lift p ha h.self_of_nhds
  have h' : B ∘ a =ᶠ[𝓝 z] b :=
    hb.unique (p := id) (c := B ∘ a) tendsto_id (fun s => (hc s).comp ht) h
  filter_upwards [hb.analytic,h'.eventuallyEq_nhds] with y hy hy' s
  exact (hy s).congr (hy'.mono fun _ he' => congrArg (fun t => complexPointEval t s) he'.symm)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
