import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianInvolutive

/-! Real branch points and the involutive lift of complex conjugation on the marked sphere. -/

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

theorem real_lift (D : ReferencePants R P 0) :
    ∃ (π₀ : Equiv.Perm (Fin 3)) (E : Ref ≃ₜ M) (J : M ≃ₜ M)
      (L : ℍ ≃ₜ ℍ) (e : MulAut (Deck R.val)),
      E (Root) = p∞ ∧
      (∀ j : Fin 3, E (referenceCentre P j.castSucc) = φ (triple (π₀ j))) ∧
      (∀ j, ∀ᶠ x in 𝓝 (referenceCentre P j), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x) ∧
      J p∞ = p∞ ∧ (∀ z, J (φ z) = φ (star z)) ∧
      (∀ z, E (referenceProjection R (L z)) = J (E (referenceProjection R z))) ∧
      Involutive L ∧ Involutive e ∧
      ∀ (d : Deck R.val) z, L ((d : PSL2) • z) = (e d : PSL2) • L z := by
  obtain ⟨π₀,E,_,hi,hm,hg,_⟩ := reference_waist P B D (0 : Fin 1)
  obtain ⟨J,hJ,hj⟩ := extend_plane h₃ B B Complex.conjCLE.toHomeomorph
  have hstar (z) : J (φ z) = φ (star z) := hj z
  have hfix (j) : J (E (referenceCentre P j)) = E (referenceCentre P j) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [hi,hJ]
    rw [hm,hstar]
    generalize π₀ k = m
    fin_cases m <;> norm_num [triple]
  have hinv : Involutive J := by
    intro x
    by_cases hx : x = p∞
    · rw [hx,hJ,hJ]
    obtain ⟨w,rfl⟩ := (loc_range h₃ B false x).mpr hx
    rw [hstar,hstar,star_star]
  have hfree (j) : φ 1 ≠ E (referenceCentre P j) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [hi]
      exact loc_ne h₃ B 1
    rw [hm]
    intro he
    have he' := loc_injective h₃ B false he
    generalize π₀ k = m at he'
    fin_cases m <;> norm_num [triple] at he'
  obtain ⟨x,hx⟩ := (reference_range P E _).mp hfree
  change E (referenceProjection R x) = φ 1 at hx
  obtain ⟨L,hxL,hL⟩ := marked_lift P E J hfix x (by rw [hx,hstar,star_one])
  have h₂ : Involutive L := by
    have h : L ∘ L = id := by
      refine (reference_cover R E).eq_of_comp_eq (L.continuous.comp L.continuous)
        continuous_id ?_ x (by rw [Function.comp_apply,hxL,hxL]; rfl)
      funext z
      apply Subtype.ext
      change E (referenceProjection R (L (L z))) = E (referenceProjection R z)
      rw [hL,hL,hinv _]
    exact fun z => congrFun h z
  obtain ⟨e,h₂',he⟩ := involutive_deck B E J L hL h₂
  exact ⟨π₀,E,J,L,e,hi,hm,hg,hJ,hstar,hL,h₂,h₂',he⟩

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
