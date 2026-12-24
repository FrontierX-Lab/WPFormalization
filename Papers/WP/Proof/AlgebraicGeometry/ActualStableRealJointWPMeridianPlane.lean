import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianWaist
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianOrientation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusSide

/-! The oriented degree of the original developing coordinate in the round waist chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)


variable (e : Physical.Holonomy.Goldman.Periods.Filling.punctured (referenceCentre P (Fin.last 3))
    ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) (H : ℂ ≃ₜ ℂ)

def planeRead (P : PeripheralSystem R.val 4)
    (e : Physical.Holonomy.Goldman.Periods.Filling.punctured (referenceCentre P (Fin.last 3))
      ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) (H : ℂ ≃ₜ ℂ) (z : ℍ) : ℂ := H (e (ordinary P z))

theorem read_open : IsOpenMap (planeRead P e H) :=
  H.isOpenMap.comp (e.toHomeomorph.isOpenMap.comp ((projection_local R).isOpenMap.codRestrict
    (s := {Root}ᶜ) (fun z => (ordinary P z).property)))

theorem read_continuous : Continuous (planeRead P e H) :=
  H.continuous.comp (e.continuous.comp ((projection_local R).continuous.subtype_mk _))

theorem read_deck (d : Deck R.val) (z : ℍ) :
    planeRead P e H ((d : PSL2) • z) = planeRead P e H z :=
  congrArg (H ∘ e) (Subtype.ext (projection_deck d z))

theorem read_eq {x y : ℍ} (h : planeRead P e H x = planeRead P e H y) :
    ∃ d : Deck R.val, (d : PSL2) • x = y := by
  let : DiscreteTopology (L₀).group := discreteLinear R.val
  let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  have he : ordinary P x = ordinary P y := e.injective (H.injective h)
  have hp : WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀ x =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ₀ y :=
    (oldPoint_isOpenEmbedding Δ₀).injective (congrArg Subtype.val he)
  apply (projection_eq_iff R.val x y).mp
  exact congrArg (liftHomeomorph R.val L₀) hp

set_option maxHeartbeats 800000 in
-- Resolve the ordinary-surface open subtype in the composition of the two analytic charts.
theorem positive_base {K : Set ℂ} (hk : IsCompact K) (hh : EqOn H id Kᶜ)
    (γ : ℂ → ℍ) (hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω γ 0)
    {δ : ℝ} (hδ : 0 < δ) (hi : InjOn γ (ball 0 δ)) :
    positive (planeRead P e H ∘ γ) := by
  let f := e ∘ ordinary P ∘ γ
  have ho : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (ordinary P) :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp (reference_analytic R)
  have hc : ContDiffAt ℂ 1 f 0 :=
    contMDiffAt_iff_contDiffAt.mp (((e.contMDiff.comp ho) _).comp 0
      (hγ.of_le (by simp)) |>.of_le (by simp))
  let U := {w | ContDiffAt ℂ 1 f w}
  have hu : U ∈ 𝓝 (0 : ℂ) := hc.eventually (by simp)
  have ha : AnalyticAt ℂ f 0 :=
    DifferentiableOn.analyticAt (s := U) (fun _ hw =>
      ((show ContDiffAt ℂ 1 f _ from hw).differentiableAt one_ne_zero).differentiableWithinAt) hu
  obtain ⟨g,hg,hp⟩ := projection_local R (γ 0)
  let V := ball (0:ℂ) δ ∩ γ ⁻¹' g.source
  have hv : V ∈ 𝓝 (0:ℂ) := inter_mem (ball_mem_nhds _ hδ)
    (hγ.continuousAt.preimage_mem_nhds (g.open_source.mem_nhds hg))
  have hfun : InjOn f V := by
    intro x hx y hy he
    have he' : referenceProjection R (γ x) = referenceProjection R (γ y) :=
      congrArg Subtype.val (e.injective he)
    rw [hp] at he'
    exact hi hx.1 hy.1 (g.injOn hx.2 hy.2 he')
  have hn := Uniformization.deriv_ne_zero_of_injOn ha hv hfun
  exact positive_frame (positive_coordinate ha.differentiableAt.hasDerivAt hn
    (ha.eventually_analyticAt.mono fun _ h => h.continuousAt)) H hk hh

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
