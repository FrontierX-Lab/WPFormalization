import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMirrorCentre
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRealization

/-! Pass from a filled puncture to its actual labelled generator. -/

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


variable {n : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
local notation "Δ₀" => linearGroup R.val
local notation "Word" => Deck R.val
local notation "Ref" => CompleteSurface R.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
open WP.V5.GenuineChildCut

theorem labels (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R.val))
    (hF : ∀ (a : Word) z, F ((a : PSL2) • z) = (e a : PSL2) • F z)
    (h : ContractsEnds F Δ₀) (T : Ref ≃ₜ Ref)
    (hT : ∀ z, T (referenceProjection R z) = referenceProjection R (F z))
    (ht : ∀ j, T (referenceCentre P j) = referenceCentre P j) (i : Fin n) :
    IsConj (P.generator i) (e (P.generator i)) ∨
      IsConj (P.generator i)⁻¹ (e (P.generator i)) := by
  let r := classicalLift (Deck R.val) R.val.property.2
  let N := (r.equivalence.trans e).trans r.equivalence.symm
  let _ : DiscreteTopology r.group := discreteLinear R.val
  let _ : IsCancelSMul r.group ℍ := freeLinear R.val
  have hN (a : r.group) (z : ℍ) : F (a • z) = N a • F z := by
    change F ((a : SL(2, ℝ)) • z) = (N a : SL(2, ℝ)) • F z
    rw [← lift_action R.val r a, ← lift_action R.val r (N a)]
    change F ((r.equivalence a : PSL2) • z) =
      (r.equivalence (r.equivalence.symm (e (r.equivalence a))) : PSL2) • F z
    rw [r.equivalence.apply_symm_apply, hF]
  let c := peripheralCuspClassEquiv R.val r P i
  let p := peripheralPrimitive R.val r P i
  let q := cuspClassPrimitive r.group c
  have hq := (parabolicCuspClass_eq_iff r.group p q).mp (Quotient.out_eq c).symm
  obtain ⟨d, hd⟩ := fixed_end F N hN h T hT c (ht i)
  have move (b : Bool) (hb : N q.val = d * (if b then q.val⁻¹ else q.val) * d⁻¹) :
      IsConj (if b then (P.generator i)⁻¹ else P.generator i) (e (P.generator i)) := by
    obtain ⟨k, hk⟩ := conjugacy_reversal_independent_of_representative N p.val q.val b hq ⟨d, hb⟩
    apply isConj_iff.mpr
    refine ⟨r.equivalence k, ?_⟩
    have hp : r.equivalence p.val = P.generator i := r.equivalence.apply_symm_apply _
    have he : r.equivalence (N p.val) = e (P.generator i) := by
      change r.equivalence (r.equivalence.symm (e (r.equivalence p.val))) = _
      rw [r.equivalence.apply_symm_apply, hp]
    rw [hk, map_mul, map_mul, map_inv, apply_ite r.equivalence, map_inv, hp] at he
    exact he
  rcases hd with hd | hd
  · exact Or.inl (move false hd)
  exact Or.inr (move true hd)

end Mirror
end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
