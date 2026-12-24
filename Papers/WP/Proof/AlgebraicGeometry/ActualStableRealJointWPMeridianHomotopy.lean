import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianDirection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusMarkLift

/-! Lift a full turn on one closed side and retain its exact effect on the deck words. -/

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

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

theorem endpoint_transport (S : Set ℍ) (hs : IsPreconnected S)
    (B : I × ℍ → M) (hc : Continuous B) (hu : ∀ t z, z ∈ S → B (t, z) ∈ range p)
    (j : ℍ ≃ₜ ℍ) (h0 : ∀ z ∈ S, B (0, z) = p z)
    (h1 : ∀ z ∈ S, B (1, z) = p (j z))
    (z₀ : ℍ) (hz : z₀ ∈ S) (hj : j z₀ = z₀)
    (q : C(I, ℍ)) (hq : ∀ t, p (q t) = B (t, z₀)) (hq0 : q 0 = z₀)
    (d : Word) (hd : q 1 = (d : PSL2) • z₀) (w : Word) (hw : (w : PSL2) • z₀ ∈ S)
    (he : ∀ t, B (t, (w : PSL2) • z₀) = B (t, z₀)) :
    (d : PSL2) • j ((w : PSL2) • z₀) = (w : PSL2) • (d : PSL2) • j z₀ := by
  let _ := isPreconnected_iff_preconnectedSpace.mp hs
  let C := reference_cover R E
  let b : C(I × S, range p) := ⟨fun u => ⟨B (u.1,u.2), hu _ _ u.2.property⟩,
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let i : C(S, ℍ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb (z : S) : b (0, z) = rangeFactorization p (i z) := Subtype.ext (h0 _ z.property)
  let L := C.liftHomotopy b i hb
  have hl (t : I) (z : S) : p (L (t, z)) = B (t, z) :=
    congrArg Subtype.val (congrFun (C.liftHomotopy_lifts b i hb) (t, z))
  let x : S := ⟨z₀,hz⟩
  let y : S := ⟨(w : PSL2) • z₀,hw⟩
  have hx : (fun t => L (t, x)) = q := by
    refine C.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      q.continuous ?_ 0 ?_
    · exact funext fun t => Subtype.ext ((hl t x).trans (hq t).symm)
    · exact (C.liftHomotopy_zero b i hb x).trans hq0.symm
  have hy : (fun t => L (t, y)) = fun t => (w : PSL2) • q t := by
    refine C.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      ((isometry_smul ℍ (w : PSL2)).continuous.comp q.continuous) ?_ 0 ?_
    · funext t
      apply Subtype.ext
      change p (L (t, y)) = E (referenceProjection R ((w : PSL2) • q t))
      rw [hl,projection_deck]
      exact (he t).trans (hq t).symm
    · exact (C.liftHomotopy_zero b i hb y).trans
        (congrArg (fun z : ℍ => (w : PSL2) • z) hq0.symm)
  have ht : (fun z : S => L (1, z)) = fun z : S => (d : PSL2) • j z.val := by
    refine C.eq_of_comp_eq (L.continuous.comp (continuous_const.prodMk continuous_id))
      ((isometry_smul ℍ (d : PSL2)).continuous.comp
        (j.continuous.comp continuous_subtype_val)) ?_ x ?_
    · funext z
      apply Subtype.ext
      change p (L (1, z)) = E (referenceProjection R ((d : PSL2) • j z.val))
      rw [hl,projection_deck]
      exact h1 z.val z.property
    · change L (1, x) = (d : PSL2) • j z₀
      rw [hj]
      exact (congrFun hx 1).trans hd
  rw [hj,←hd]
  exact (congrFun ht y).symm.trans (congrFun hy 1)

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
