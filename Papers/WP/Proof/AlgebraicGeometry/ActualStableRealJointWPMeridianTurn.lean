import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianWindow

/-! The marked coordinates of the two ends differ by one negative full twist. -/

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

theorem first_last {K : Set ℂ} (hk : IsCompact K) (hh : EqOn H id Kᶜ)
    (hr : ∀ t : unitInterval, f₀ ((a₀).axis (t.val * (a₀).period)) =
      (ρ (circleParam t.val) : ℂ))
    {r : ℝ} (h : r ∈ Strip) (E E' : Ref ≃ₜ M) (u v : Raw) (hi : E (Root) = p∞)
    (hm : ∀ j : Fin 3, E (referenceCentre P j.castSucc) = φ (![0, position (r, 0), 2] (σ j)))
    (he : ∀ z, E (referenceProjection R z) = φ (shift (r, 0) (f₀ z)))
    (he' : ∀ z, E' (referenceProjection R z) = φ (shift (r, 1) (f₀ z)))
    (hu : Developed P E u) (hv : Developed P E' v) :
    let q := toMarkedClass u
    let q' := toMarkedClass v
    let L := cuff D i
    let T y := raw (intrinsicFN F) y i
    L q' = L q ∧ T q' = T q - L q := by
  let s : S := (r, 0)
  have hs : s.1 ∈ Strip := h
  let A := H.trans (move s hs)
  have hA : EqOn A id (K ∪ closedBall 0 1)ᶜ := by
    intro z hz
    have hk' : z ∈ Kᶜ := fun hc => hz (Or.inl hc)
    have hb : z ∉ closedBall (0 : ℂ) 1 := fun hc => hz (Or.inr hc)
    change shift s (H z) = z
    rw [hh hk']
    exact shift_outer _ (le_of_not_ge (by simpa [mem_closedBall] using hb))
  have hw (t : unitInterval) : planeRead P e A ((a₀).axis (t.val * (a₀).period)) =
      (ρ (circleParam t.val) : ℂ) :=
    (congrArg (shift s) (hr t)).trans (shift_outer s (Circle.norm_coe _).ge)
  obtain ⟨J,hJ,hj⟩ := extend_plane h₃ B B (rotate 1)
  have hspin (z) : J (φ z) = φ (spin 1 z) := hj z
  have hfix (k) : J (E (referenceCentre P k)) = E (referenceCentre P k) := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [hi,hJ]
    rw [hm,hspin]
    congr 1
    generalize σ j = l
    fin_cases l
    · exact (inner_end _).symm.trans (inner_fixed 1 (by norm_num))
    · exact (inner_end _).symm.trans (inner_fixed 1 ((position_norm hs).trans_le h.2.le))
    · exact spin_outer _ (by norm_num)
  have hwin (z) (hl : 3 / 4 < ‖z‖) (hg : ‖z‖ ≤ 1) : φ z ∈ range (E ∘ referenceProjection R) :=
    (reference_range P E _).mp (window P B σ hs E hi hm z (h.2.trans hl)
      (hg.trans_lt (by norm_num)))
  obtain ⟨l,hl,h₁,h₂⟩ := lifted_turn P e A (D.sides i) ρ E φ (loc_analytic h₃ B false).continuous
    he hw (hk.union (isCompact_closedBall 0 1)) hA hwin J hfix hspin
  refine twist_read P E F i E' u v hu hv l (fun z => ?_) h₁ h₂
  rw [hl,Function.comp_apply,he,hspin,he',shift_one]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
