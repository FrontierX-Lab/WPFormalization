import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMarkedIdentity
import Papers.WP.Proof.Local.FullWordCut.AxisSets

/-! Recover a labelled wall from the negative primitive translation in its own frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut

open WP.V5.Local.FullWordCut

set_option maxHeartbeats 300000 in
-- Compare deck translations through the native equivalence and PSL projection.
theorem wall_axis (o : ℍ) (ho : o ∈ interior C) (j : BoundaryWall C) {u : l.group}
    {x : ℝ} (hx : 0 < x) (h : same (matrix o ho j u) (diagonal (-x))) :
    axisSet (ρ.val.hom ((δ).symm u)) = j.val := by
  have he : (QuotientGroup.mk u.val : PSL2) = ρ.val.hom ((δ).symm u) := by
    let d := (δ).symm u
    have hh (b : Deck R.val) : (QuotientGroup.mk (δ b).val : PSL2) = ρ.val.hom b := by
      rw [l.projects]
      exact congrArg Subtype.val (l.equivalence.apply_symm_apply (ρ.val.hom.rangeRestrict b))
    exact (congrArg (fun t : l.group => (QuotientGroup.mk t.val : PSL2))
      ((δ).apply_symm_apply u)).symm.trans (hh d)
  have ht := h.inv
  rw [matrix_inv, diagonal_inv, neg_neg] at ht
  rw [← he, ← axisSet_inv, ← (wallFrame_spec C o ho j).1]
  rw [← QuotientGroup.mk_inv, ← Subgroup.coe_inv]
  refine axisSet_eq_range (QuotientGroup.mk (u⁻¹ : l.group).val) _ (isometry_conjugateAxis
    (wallFrame C o ho j)) x hx ?_
  exact axis_of_same o ho j ht

theorem wall_translate {a b d : Deck R.val}
    {j k : BoundaryWall C} (hj : axisSet (ρ.val.hom a) = j.val)
    (hk : axisSet (ρ.val.hom b) = k.val) (e : b = d * a * d⁻¹) :
    move hG (δ d) j = k := by
  apply Subtype.ext
  rw [← hk, e, map_mul, map_mul, map_inv, axisSet_conjugate, hj]
  have he : (QuotientGroup.mk (δ d).val : PSL2) = ρ.val.hom d := by
    rw [l.projects]
    exact congrArg Subtype.val (l.equivalence.apply_symm_apply (ρ.val.hom.rangeRestrict d))
  rw [← he]
  rfl

end WP.Geometry.HyperbolicGaps.Normal
