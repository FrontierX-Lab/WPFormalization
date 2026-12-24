import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereDiskMove
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereCentered

/-! Disk lifts seen from a fixed sphere with the last puncture at infinity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

namespace Monodromy

local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
    (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]

variable (E : CompleteSurface R.val ≃ₜ Surface h₃ B) (F : ℍ ≃ₜ ℍ) (S : SL(2, ℝ))

theorem fixed_finite (hE : E (referenceCentre P (Fin.last 3)) = loc h₃ B true 0) (w : ℍ) :
    loc h₃ B false (read h₃ B false (E (referenceProjection (R) w))) =
      E (referenceProjection (R) w) := by
  have hn : E (referenceProjection (R) w) ≠ loc h₃ B true 0 := by
    rw [← hE]
    intro h
    exact Sum.inl_ne_inr (E.injective h)
  obtain ⟨z, hz⟩ := (loc_range h₃ B false _).mpr hn
  rw [hz, read_loc]

theorem fixed_smooth (hE : E (referenceCentre P (Fin.last 3)) = loc h₃ B true 0)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm))
    {z : ℂ} (hz : z ∈ 𝔻₀) : ContDiffAt ℂ 1 (sheet h₃ B E F S) z := by
  have h := read_analytic h₃ B false (sheet h₃ B E F S z)
  unfold sheet at h
  rw [fixed_finite P B E hE] at h
  have ht := (hF _).comp z (diskLift_smooth S hz)
  exact (h.comp z ht).contDiffAt.of_le (by simp)

theorem fixed_injective (hE : E (referenceCentre P (Fin.last 3)) = loc h₃ B true 0)
    {z : ℂ} (hz : z ∈ 𝔻₀) :
    ∃ U ∈ 𝓝 z, InjOn (sheet h₃ B E F S) U := by
  obtain ⟨e, he, he'⟩ := (projection_local (R)) (F.symm (diskLift S z))
  have hh := F.symm.continuous.continuousAt.comp (diskLift_smooth S hz).continuousAt
  have h := hh.eventually (e.open_source.eventually_mem he)
  refine ⟨_, inter_mem (isOpen_ball.mem_nhds hz) h, ?_⟩
  intro a ha b hb hab
  have hk := congrArg (loc h₃ B false) hab
  unfold sheet at hk
  rw [fixed_finite P B E hE, fixed_finite P B E hE] at hk
  have hw := E.injective hk
  rw [he'] at hw
  have hu := F.symm.injective (e.injOn ha.2 hb.2 hw)
  rw [← diskRead_lift S ha.1, ← diskRead_lift S hb.1, hu]

theorem fixed_regular (hE : E (referenceCentre P (Fin.last 3)) = loc h₃ B true 0)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ((E ∘ referenceProjection R) ∘ F.symm))
    (z : ℂ) (hz : z ∈ 𝔻₀) :
    AnalyticAt ℂ (sheet h₃ B E F S) z ∧ deriv (sheet h₃ B E F S) z ≠ 0 := by
  have hd : DifferentiableOn ℂ (sheet h₃ B E F S) 𝔻₀ := fun _ hw =>
    ((fixed_smooth P B E F S hE hF hw).differentiableAt one_ne_zero).differentiableWithinAt
  have ha := hd.analyticOnNhd isOpen_ball z hz
  obtain ⟨U, hu, hi⟩ := fixed_injective P B E F S hE hz
  exact ⟨ha, Uniformization.deriv_ne_zero_of_injOn ha hu hi⟩



end Monodromy
end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
