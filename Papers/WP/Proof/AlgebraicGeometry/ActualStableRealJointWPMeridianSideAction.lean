import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianSpin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianDeck

/-! The original outer subgroup stays fixed and the inner subgroup acquires one conjugation. -/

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

variable {a : PSLAxis R.val} (s : CutSides a) (ρ : Circle ≃ₜ Circle)
local notation "f" => planeRead P e H

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

variable (φ : ℂ → M) (hφ : Continuous φ)
    (he : ∀ z, E (referenceProjection R z) = φ (planeRead P e H z))
    (j : ℍ ≃ₜ ℍ)
    (hj : ∀ z, E (referenceProjection R (j z)) = φ (spin 1 (planeRead P e H z)))
    (hj0 : j (a.axis 0) = a.axis 0)

include he hj hj0 in
theorem outer_action (c : CutComponent a)
    (hcl : axisWall a ⊆ frontier (componentRegion a c))
    (ho : ∀ z ∈ componentRegion a c, 1 < ‖f z‖) :
    ∀ w ∈ componentStabilizer a c, ∀ x : ℍ, j ((w : PSL2) • x) = (w : PSL2) • j x := by
  let S := closure (componentRegion a c)
  let z₀ := a.axis 0
  have hs : ∀ z ∈ S, 1 ≤ ‖f z‖ := fun _ h =>
    closure_minimal (t := {u | 1 ≤ ‖f u‖}) (fun z hz => (ho z hz).le)
      (isClosed_le continuous_const (read_continuous P e H).norm) h
  have hz : z₀ ∈ S := (hcl ⟨0,rfl⟩).1
  have ha : EqOn j id S := by
    let _ := isPreconnected_iff_preconnectedSpace.mp (side_connected c).closure
    have h : (fun z : S => j z.val) = Subtype.val := by
      refine (reference_cover R E).eq_of_comp_eq
        (j.continuous.comp continuous_subtype_val) continuous_subtype_val ?_ ⟨z₀,hz⟩ hj0
      funext z
      apply Subtype.ext
      change E (referenceProjection R (j z.val)) = E (referenceProjection R z.val)
      rw [hj,spin_outer 1 (hs z z.property),he]
    exact fun z hz' => congrFun h ⟨z,hz'⟩
  intro w hw
  have him : (fun z : ℍ => (w : PSL2) • z) '' componentRegion a c = componentRegion a c := hw
  have hw' : (w : PSL2) • z₀ ∈ S := by
    have hl := image_closure_subset_closure_image (isometry_smul ℍ (w : PSL2)).continuous
      (s := componentRegion a c) (mem_image_of_mem _ hz)
    unfold S
    exact him ▸ hl
  have hwd (u : Word) (z : ℍ) : p (j ((u : PSL2) • z)) = p (j z) := by
    dsimp only [Function.comp_apply]
    rw [hj,hj,read_deck]
  have ht := deck_transport E j hwd 1 w (z₀ := z₀) (by
    rw [ha hw', ha hz,Subgroup.coe_one,one_smul,one_smul]
    rfl)
  simpa using ht

include he hφ hj hj0 in
theorem inner_action (c : CutComponent a)
    (hcl : axisWall a ⊆ frontier (componentRegion a c))
    (ho : ∀ z ∈ componentRegion a c, ‖f z‖ < 1)
    (hA : ∀ u, 3 / 4 < ‖u‖ → ‖u‖ ≤ 1 → φ u ∈ range p)
    (hB : ‖f (a.axis 0)‖ = 1)
    (q : C(I, ℍ)) (hq0 : q 0 = a.axis 0)
    (hq : ∀ t, f (q t) = (circleParam (-(t : ℝ)) : ℂ) * f (a.axis 0))
    (d : Word) (hd : q 1 = (d : PSL2) • a.axis 0) :
    ∀ w ∈ componentStabilizer a c, ∀ x : ℍ,
      j ((w : PSL2) • x) = ((d⁻¹ * w * d : Word) : PSL2) • j x := by
  let B (v : I × ℍ) := φ (inner v.1.val (f v.2))
  have hb : Continuous B := hφ.comp (inner_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((read_continuous P e H).comp continuous_snd)))
  refine side_transport E c _ (hcl ⟨0,rfl⟩) B hb ?_ j ?_ ?_ hj0 q ?_ hq0 d hd ?_
  · intro t z hz
    have hs : ‖f z‖ ≤ 1 :=
      closure_minimal (t := {u | ‖f u‖ ≤ 1}) (fun x hx => (ho x hx).le)
        (isClosed_le (read_continuous P e H).norm continuous_const) hz
    dsimp only [B]
    rcases le_or_gt ‖f z‖ (3 / 4) with h | h
    · rw [inner_fixed t h,← he]
      exact mem_range_self _
    exact hA _ (by rw [inner_norm]; exact h) (by rw [inner_norm]; exact hs)
  · intro z
    exact (congrArg φ (inner_start _)).trans (he z).symm
  · intro z
    exact (congrArg φ (inner_end _)).trans (hj z).symm
  · intro t
    dsimp only [B,Function.comp_apply]
    rw [he,hq,inner,taper_zero hB.ge,zero_sub,mul_neg_one]
  · intro t w z
    dsimp only [B]
    rw [read_deck]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
