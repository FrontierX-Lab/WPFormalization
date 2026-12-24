import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreExclude
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndAssembly

/-! Orient the retained cusp in the ambient group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise
open WP.Geometry.HyperbolicModel.Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar
namespace Shore
local notation "SL₂" => SL(2, ℝ)
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)



variable {Γ : SurfaceGroup} {T : CofiniteSurfaceGroup} {k : ℕ} {L : Fin k → ℝ}
  (Q : PeripheralSystem T.val k) (ρ : BorderedWP.MarkedRepresentation Q L)
  (f : Deck T.val ≃* Deck Γ) (hρ : ∀ w, ρ.val.hom w = (f w : PSL2)) (j : Fin k)
  (hj : PositiveParabolicPSL (Q.generator j : PSL2))


include ρ hρ hj in
theorem native_label {R : CofiniteSurfaceGroup} (h : Deck Γ ≤ Deck R.val)
    (x : Deck R.val) (hx : PositiveParabolicPSL (x : PSL2))
    (hp : pslConjugateOrInverse x (Subgroup.inclusion h (f (Q.generator j)))) :
    IsConj x (Subgroup.inclusion h (f (Q.generator j))) := by
  obtain ⟨d,hd | hd⟩ := hp
  · exact isConj_iff.mpr ⟨d,hd.symm⟩
  obtain ⟨F,hF,he⟩ := ρ.property.marking
  apply (no_negative_image Q F hF ρ.val.hom he (Q.generator j) hj).elim
  refine hx.trans (isConj_iff.mpr ⟨d,?_⟩)
  rw [hρ]
  change (d : PSL2) * (x : PSL2) * (d : PSL2)⁻¹ =
    (Subgroup.inclusion h (f (Q.generator j)) : PSL2)⁻¹
  rw [hd,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv]
  group

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
