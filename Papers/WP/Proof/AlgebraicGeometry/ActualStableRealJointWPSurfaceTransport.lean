import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceCompact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceSeparated
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransport

/-! An isomorphism of stable curves is holomorphic on the actual surface. -/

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

def transport (x : Surface hr C) : Surface hr C' :=
  ⟨x.point ≫ a.iso.hom, by rw [Category.assoc, a.hom_over, x.ground]⟩

theorem transport_eq (D : Disk C.prestable.projection) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r) :
    transport hr a (parametrization hr D z) = parametrization hr (D.along a) z := by
  apply Surface.ext
  change (parametrization hr D z).point ≫ a.iso.hom = _
  rw [param_point hr D hz, param_point hr (D.along a) hz, Disk.along_point]

variable [Smooth C.prestable.projection] [Smooth C'.prestable.projection]

theorem transport_continuous (x : Surface hr C) : ContinuousAt (transport hr a) x := by
  obtain ⟨D, h⟩ := covered hr C x
  let e := diskChart hr C D
  let f := diskChart hr C' (D.along a)
  have hd : x ∈ e.source := h
  have hf : e x ∈ f.symm.source := e.map_source hd
  apply ((f.symm.continuousAt hf).comp (e.continuousAt hd)).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hd] with y hy
  exact (congrArg (transport hr a) (e.left_inv hy).symm).trans (transport_eq hr a D (e.map_source
    hy))

theorem transport_holomorphic : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (transport hr a) := by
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
  change ContDiffWithinAt ℂ ∞ (coordinate hr E ∘ transport hr a ∘ parametrization hr D) _ z
  suffices h' : AnalyticAt ℂ (coordinate hr E ∘ transport hr a ∘ parametrization hr D) z from
    h'.contDiffAt.contDiffWithinAt
  apply (analytic_transition hr (D.along a) E h).congr
  filter_upwards [isOpen_ball.eventually_mem hz] with t ht
  exact congrArg (coordinate hr E) (transport_eq hr a D ht).symm

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
