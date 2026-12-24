import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianAlign
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianSmall

/-! C¹ dependence of the actual Fenchel–Nielsen readings along the complete polar family. -/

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

theorem position_smooth : ContDiff ℝ 1 position := by
  have hr : ContDiff ℝ 1 (fun s : S => (s.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ 1 (fun s : S => (circleParam s.2 : ℂ)) := by
    simp only [circleParam,AddCircle.toCircle_apply_mk,Circle.coe_exp]
    change ContDiff ℝ 1 (fun s : S =>
      Complex.exp (Complex.ofRealCLM (2 * Real.pi / 1 * s.2) * Complex.I))
    fun_prop
  exact hr.mul ht

theorem coordinates_smooth
    (E : S → Ref ≃ₜ M) (q : S → Raw)
    (h : ∀ s : S, s.1 ∈ Strip → E s (Root) = p∞ ∧
      (∀ i : Fin 3, E s (referenceCentre P i.castSucc) = φ (![0, position s, 2] (σ i))) ∧
      (∀ i, ∀ᶠ x in 𝓝 (referenceCentre P i), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (E s) x) ∧
      (∀ z, E s (referenceProjection R z) = φ (shift s (f₀ z))) ∧ Developed P (E s) (q s))
    {s : S} (hs : s.1 ∈ Strip) :
    ContDiffAt ℝ 1 (coords (intrinsicFN F) ∘ toMarkedClass ∘ q) s := by
  obtain ⟨hi,hm,hg,_⟩ := h s hs
  obtain ⟨u,J,hu,hc,h₀,hJ⟩ := small_motion P B (E s) F σ (position s)
    (hs.1.trans_eq (position_norm hs).symm)
    ((position_norm hs).trans_lt (hs.2.trans (by norm_num))) hm hi hg
  have hp := position_smooth.continuous
  have ha := aligned P e H B σ E q h hs (u ∘ position) (J ∘ position)
    (hc.comp ((hp.comp continuous_fst).prodMk continuous_snd)) h₀
    (hp.continuousAt.eventually hJ)
  apply (hu.comp s position_smooth.contDiffAt).congr_of_eventuallyEq
  filter_upwards [ha] with y hy
  exact congrArg (coords (intrinsicFN F)) hy

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
