import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledModuli

/-! The disk atlas identifies every algebraic arrow with an analytic diffeomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable

local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)

namespace Surface

variable {C} {C' : StableMarkedCurveFamily G₀ g n} (a : C ⟶ C')

variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]

theorem transport_analytic : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (transport hr a) := by
  intro x
  refine contMDiffAt_iff.mpr ⟨transport_continuous hr a x, ?_⟩
  let D := (covered hr C x).choose
  let E := (covered hr C' (transport hr a x)).choose
  have hx : D.inner x.point := (covered hr C x).choose_spec
  have hE : E.inner (transport hr a x).point := (covered hr C' (transport hr a x)).choose_spec
  let z := coordinate hr D x
  have hz : z ∈ ball (0 : ℂ) D.r := (coordinate_spec hr D hx).1
  have he : parametrization hr (D.along a) z = transport hr a x :=
    (transport_eq hr a D hz).symm.trans
      (congrArg (transport hr a) ((localEquiv hr D).left_inv hx))
  have h : z ∈ ((localEquiv hr (D.along a)).symm.trans (localEquiv hr E)).source :=
    ⟨hz, show E.inner (parametrization hr (D.along a) z).point by rw [he]; exact hE⟩
  change ContDiffWithinAt ℂ ω (coordinate hr E ∘ transport hr a ∘ parametrization hr D) _ z
  suffices h' : AnalyticAt ℂ (coordinate hr E ∘ transport hr a ∘ parametrization hr D) z from
    h'.contDiffAt.contDiffWithinAt
  apply (analytic_transition hr (D.along a) E h).congr
  filter_upwards [isOpen_ball.eventually_mem hz] with t ht
  exact congrArg (coordinate hr E) (transport_eq hr a D ht).symm


def analyticTransport : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface hr C' :=
  ⟨⟨transport hr a, transport hr (Groupoid.inv a), transport_left hr a, transport_right hr a⟩,
    transport_analytic hr a, transport_analytic hr (Groupoid.inv a)⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
