import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndImage
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanReferencePair

/-! Every permutation preserves the genuine positive peripheral generators up to conjugacy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.BorderedSource
local notation "π₀" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))

open WP.V5.Local.WPSource WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicMargulis

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)

open WP.V5.BoundaryRelabelProposal WP.V5.Local.Joint

theorem forward_conjugacy {T : SurfaceGroup} {x y : Deck T}
    (h : pslConjugateOrInverse x y)
    (hx : PositiveParabolicPSL (x : PSL2)) (hy : ¬ PositiveParabolicPSL (y : PSL2)⁻¹) :
    IsConj x y := by
  obtain ⟨d,hd|hd⟩ := h
  · exact isConj_iff.mpr ⟨d,hd.symm⟩
  exfalso
  apply hy
  apply hx.trans
  apply isConj_iff.mpr
  refine ⟨d,?_⟩
  rw [hd,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv]
  group

theorem forward_relabel (hS : ∀ i, PositiveParabolicPSL (S.generator i : PSL2))
    (tau : Equiv.Perm (Fin n)) :
    ∃ e : MulAut (Deck R.val), ∀ i, IsConj (S.generator (tau i)) (e (S.generator i)) := by
  obtain ⟨p⟩ := nonempty_peripheralRelabelling S tau
  refine ⟨p.deck,fun i => forward_conjugacy (p.peripheral i) (hS _) ?_⟩
  exact no_negative_image S p.lift p.lift_isotopy (fun a => (p.deck a : PSL2))
    p.lift_equivariant _ (hS i)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
