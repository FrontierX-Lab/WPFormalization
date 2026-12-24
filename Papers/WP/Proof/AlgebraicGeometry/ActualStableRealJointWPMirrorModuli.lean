import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorLabels
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli

/-! Descent of the reflected representation to the labelled moduli space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk


open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.RawFibre.Cusps WP.V5.Stage1.CyclicUnfold
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.FilledComplex
namespace Mirror

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {n : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
local notation "Δ₀" => linearGroup R.val
local notation "Word" => Deck R.val
local notation "Ref" => CompleteSurface R.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
open WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP
variable (e : MulAut (Deck R.val)) (κ : BorderedWP.MarkedRepresentation P 0 →
  BorderedWP.MarkedRepresentation P 0)

theorem descends
    (he : ∀ j, IsConj (P.generator j) (e (P.generator j)) ∨
        IsConj (P.generator j)⁻¹ (e (P.generator j)))
    (hk : ∀ (u : Raw) (a : Word), (κ u).val.hom a = reflectingPSL (u.val.hom (e a)))
    (u v : Raw) (h : toModuli u = toModuli v) : toModuli (κ u) = toModuli (κ v) := by
  have ht : FN.toUnmarkedClass (completeMarking u) = FN.toUnmarkedClass (completeMarking v) :=
    congrArg (actualZeroSliceIdentification P).moduli h
  obtain ⟨d, hd, c, hc⟩ := (actualOrbitDictionary P _ _).mpr
    ((toUnmarkedClass_eq_iff_labelledImageEquivalent P _ _).mp ht)
  change ∀ a : Word, v.val.hom a = c⁻¹ * u.val.hom (d a) * c at hc
  let A := reflectingPSL c
  let b := (e.trans d).trans e.symm
  have hq (a : Word) :
      (κ v).val.hom a = A⁻¹ * (κ u).val.hom (b a) * A := by
    rw [hk, hk, hc, map_mul, map_mul, map_inv]
    change _ = A⁻¹ * reflectingPSL (u.val.hom (e (e.symm (d (e a))))) * A
    rw [e.apply_symm_apply]
  refine Quot.sound ((actualOrbitDictionary P (completeMarking (κ u))
    (completeMarking (κ v))).mpr ⟨A, ?_, ?_⟩)
  · intro x
    change x ∈ (κ v).val.hom.range ↔ A * x * A⁻¹ ∈ (κ u).val.hom.range
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨b a, by rw [hq]; group⟩
    rintro ⟨w, hw⟩
    obtain ⟨a, rfl⟩ := b.surjective w
    exact ⟨a, by rw [hq, hw]; group⟩
  intro j
  obtain ⟨w, hw⟩ := preserves P e d hd.1 he j
  refine ⟨e.symm w, ?_⟩
  change (κ v).val.hom (P.generator j) = A⁻¹ *
    ((κ u).val.hom (e.symm w) * (κ u).val.hom (P.generator j) *
    ((κ u).val.hom (e.symm w))⁻¹) * A
  have hb : b (P.generator j) = e.symm w * P.generator j * (e.symm w)⁻¹ := by
    change e.symm (d (e (P.generator j))) = _
    rw [hw, map_mul, map_mul, map_inv, e.symm_apply_apply]
  rw [hq, hb, map_mul, map_mul, map_inv]

end Mirror
end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
