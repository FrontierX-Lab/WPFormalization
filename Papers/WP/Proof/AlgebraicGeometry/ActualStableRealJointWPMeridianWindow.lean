import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusMarked

/-! A genuine embedded annulus for the deformed marking, with the specified meridian and labels. -/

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

variable {D : ReferencePants R P 0} (F : ClassicalFNCoordinates D 0)
    (i : Fin (WP.dimension 0 4)) (ρ : Circle ≃ₜ Circle)
local notation "a₀" => D.axis i

theorem window {s : S} (hs : s.1 ∈ Strip) (E : Ref ≃ₜ M) (hi : E (Root) = p∞)
    (hm : ∀ j : Fin 3, E (referenceCentre P j.castSucc) = φ (![0, position s, 2] (σ j))) :
    ∀ z : ℂ, s.1 < ‖z‖ → ‖z‖ < 2 → ∀ j, φ z ≠ E (referenceCentre P j) := by
  intro z h₁ h₂ j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [hi]
    exact loc_ne h₃ B _
  rw [hm]
  intro h
  have he := loc_injective h₃ B false h
  generalize σ k = l at he
  rw [he] at h₁ h₂
  fin_cases l
  · exact (hs.1.trans h₁).ne (show ‖(0:ℂ)‖ = 0 from norm_zero).symm
  · exact h₁.ne (position_norm hs).symm
  · norm_num at h₂

include F in
theorem bound_marks
    (hr : ∀ t : unitInterval, f₀ ((a₀).axis (t.val * (a₀).period)) =
      (ρ (circleParam t.val) : ℂ))
    {s : S} (hs : s.1 ∈ Strip) (E : Ref ≃ₜ M) (u : Raw) (hi : E (Root) = p∞)
    (hm : ∀ j : Fin 3, E (referenceCentre P j.castSucc) = φ (![0, position s, 2] (σ j)))
    (he : ∀ z, E (referenceProjection R z) = φ (shift s (f₀ z))) (hu : Developed P E u) :
    cuff D i (toMarkedClass u) ≤ annulusPeriod s.1 2 ∧
      ∃ K : M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage u),
        (∀ j : Fin 3, K (φ (![0, position s, 2] (σ j))) = markedCentre u j.castSucc) ∧
          K p∞ = markedCentre u (Fin.last 3) := by
  obtain ⟨L,hL,h,ha⟩ := hu
  obtain ⟨K,hK,_⟩ := projected_filling u E L hL h ha
  refine ⟨?_,K,fun j => by rw [←hm,hK],by rw [←hi,hK]⟩
  let p : C(unitInterval, ℍ) :=
    ⟨fun t => (a₀).axis (t.val * (a₀).period),
      (a₀).isometry.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
  rw [←chart_length F,F.actualLength]
  refine marked_annulus u E L hL h ha hs.1 (d := 1) (by linarith [hs.2]) (by norm_num)
    φ (fun z _ _ => loc_analytic h₃ B false z) (window P B σ hs E hi hm) ρ (a₀).deck p ?_ ?_
  · intro t
    change E (referenceProjection R ((a₀).axis (t.val * (a₀).period))) = _
    rw [he,hr,shift_outer _ (Circle.norm_coe _).ge,Complex.ofReal_one,one_mul]
    rfl
  · change (a₀).axis ((1:unitInterval).val * (a₀).period) =
      ((a₀).deck : PSL2) • (a₀).axis ((0:unitInterval).val * (a₀).period)
    simp [(a₀).translates]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
