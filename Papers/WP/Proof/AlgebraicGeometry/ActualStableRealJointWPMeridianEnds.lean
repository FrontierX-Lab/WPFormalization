import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianAnalytic

/-! The reflected lift is complex analytic on all ordinary sheets near the marked points. -/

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

open _root_.AlgebraicGeometry CategoryTheory WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)

variable (B : StableMarkedCurveFamily G₀ 0 3) [Smooth B.prestable.projection]
local notation "M" => Surface h₃ B
local notation "Ref" => CompleteSurface R.val
local notation "φ" => loc h₃ B false
local notation "p∞" => loc h₃ B true 0

open WP.Topology.PlanarJordanBridge
local notation "Strip" => Ioo (0 : ℝ) (3 / 4)
local notation "S" => (ℝ × ℝ)
variable {r t : ℝ}

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
local notation "Raw" => MarkedRepresentation P 0
local notation "f₀" => planeRead P e H
variable (σ : Equiv.Perm (Fin 3))

open WP.Geometry.HyperbolicModel Mirror

theorem reflected_near (E : Ref ≃ₜ M) (J : M ≃ₜ M) (L : ℍ ≃ₜ ℍ) (T : Ref ≃ₜ Ref)
    (hi : E (Root) = p∞)
    (hg : ∀ j, ∀ᶠ x in 𝓝 (referenceCentre P j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x)
    (hj : ∀ z, J (φ z) = φ (star z))
    (hL : ∀ z, E (referenceProjection R (L z)) = J (E (referenceProjection R z)))
    (ht : ∀ i, T (referenceCentre P i) = referenceCentre P i)
    (hT : ∀ z, T (referenceProjection R z) = referenceProjection R (L z))
    (i : Fin 4) :
    ∃ U ∈ 𝓝 (referenceCentre P i), ∀ z : ℍ, referenceProjection R z ∈ U →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (L.trans vertical) z := by
  let p := E ∘ referenceProjection R
  let g := read h₃ B false ∘ p
  have hf (z) : p z = φ (g z) := by
    have hx : p z ≠ p∞ :=
      hi ▸ (reference_range P E _).mpr ⟨z,rfl⟩ (Fin.last 3)
    obtain ⟨x,hx'⟩ := (loc_range h₃ B false (p z)).mpr hx
    rw [show g z = read h₃ B false (p z) from rfl,hx',read_loc]
  have h : IsLocallyInjective g := by
    intro z
    obtain ⟨U,ho,hz,hu⟩ := (projection_local R).isLocallyInjective z
    refine ⟨U,ho,hz,fun x hx y hy he => hu hx hy (E.injective ?_)⟩
    exact (hf x).trans ((congrArg φ he).trans (hf y).symm)
  have he (z) : g (L z) = star (g z) := by
    apply loc_injective h₃ B false
    rw [←hf,←hj,←hf]
    exact hL z
  have ha (z) (hz : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E (referenceProjection R z)) :
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g z :=
    (read_analytic h₃ B false (g z)).comp_of_eq (hz.comp z (reference_analytic R z)) (hf z)
  let A := {x | ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x}
  have hm : ∀ᶠ x in 𝓝 (T (referenceCentre P i)), A ∈ 𝓝 x := by
    rw [ht]
    exact eventually_eventually_nhds.mpr (hg i)
  refine ⟨A ∩ T ⁻¹' {x | A ∈ 𝓝 x}, inter_mem (hg i) (T.continuous.continuousAt.eventually hm),
    fun z hz => reflected_sheet L g h he z (ha z hz.1) ?_⟩
  have hz' : A ∈ 𝓝 (T (referenceProjection R z)) := hz.2
  rw [hT] at hz'
  filter_upwards [(reference_analytic R (L z)).continuousAt hz'] with w hw
  exact ha w hw

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
