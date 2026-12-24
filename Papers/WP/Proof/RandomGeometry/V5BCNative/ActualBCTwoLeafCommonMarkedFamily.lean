import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafCommonCusps
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafMarkedTwistCalibration
import Papers.WP.Proof.Local.CoreMarking.OrientedFiniteEnds
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration

/-! Realize the original varying fold group in a single marked
representation space using the ordinary finite-ends marking theorem. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.CyclicMetric WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicCusps

/-- Evaluation of the fixed original basis at the new point of the
original angle cell, viewed in the reference representation space. -/
def bcTwoLeafVaryingRepresentation (p q : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) :
    Representation (actualBCTwoLeafCofinite p R) :=
  ⟨(Deck (actualBCTwoLeafCofinite q S).val).subtype.comp
    (bcTwoLeafDeckChange p q R S).toMonoidHom⟩

private theorem bc_two_leaf_varying_range (p q : ℝ × ℝ)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) :
    (bcTwoLeafVaryingRepresentation p q R S).hom.range =
      Deck (actualBCTwoLeafCofinite q S).val := by
  unfold bcTwoLeafVaryingRepresentation
  rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr (bcTwoLeafDeckChange p q R S).surjective,
    Subgroup.map_top,Subgroup.range_subtype]

set_option maxHeartbeats 900000 in
-- The original pure-cusp core and type-preserving marking have dependent deck data.
private theorem bc_two_leaf_geometric_marking (hClassical : ClassicalOrientedFiniteEndsMarking)
    (p q : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) (hq : q ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) :
    HasGeometricMarking (actualBCTwoLeafCofinite p R) (bcTwoLeafVaryingRepresentation p q R S) := by
  let T := actualBCTwoLeafCofinite q S
  let P : PeripheralSystem (actualBCTwoLeafCofinite p R).val 4 := R.cusps.peripheral
  let Q : PeripheralSystem T.val 4 := S.cusps.peripheral
  let l := S.cusps.lift
  let _ : DiscreteTopology l.group := S.cusps.discrete
  let _ : IsCancelSMul l.group ℍ := S.cusps.free
  let ρ := bcOriginalIdentityMarked Q
  let σ : BorderedWP.MarkedRepresentation Q (fun _ => 0) :=
    ⟨ρ.val,(BorderedWP.actual_zero_mixedAdmissible_iff Q _).mpr ρ.property⟩
  have hCore := BorderedWP.actual_zero_mixed_core_eq_univ Q σ
  change CoreCover.coreDomain (Deck T.val).subtype.range = univ at hCore
  rw [Subgroup.range_subtype] at hCore
  have hBound : boundary l.group (CoreCover.coreDomain (Deck T.val)) = ∅ := by
    rw [hCore]
    simp [boundary,imageDomain_univ]
  have hCount : Nat.card (ParabolicCuspClass l.group) +
      Nat.card (ConnectedComponents (boundary l.group (CoreCover.coreDomain (Deck T.val)))) =
        4 := by
    rw [actual_cuspClass_card T.val l Q,hBound]
    refine (congrArg (fun k : ℕ => 4 + k) (@Nat.card_of_isEmpty _ ⟨?_⟩)).trans (add_zero 4)
    intro c
    obtain ⟨y,_⟩ := ConnectedComponents.surjective_coe c
    exact y.property
  let e := bcTwoLeafDeckChange p q R S
  refine hClassical _ P T.val l e ?_ ?_ hCount (fun j => Or.inl ?_) ⟨0,?_⟩
  · exact WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
      T.val T.property.2
  · exact deck_not_isCyclic_of_finite_area T.val T.property.2
  · exact (actual_bc_two_leaf_deck_change_parabolic p q hp hq R S _).mpr (P.parabolic j)
  · exact actual_bc_two_leaf_deck_change_root p q R S

/-- In a single labelled reference, the actual varying BC surface is a
finite-area marked representation with the original based word values. -/
def bcTwoLeafVaryingMarked (hClassical : ClassicalOrientedFiniteEndsMarking)
    (p q : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) (hq : q ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) :
    MarkedRepresentation (R := actualBCTwoLeafCofinite p R) R.cusps.peripheral := by
  let T := actualBCTwoLeafCofinite q S
  let ρ := bcTwoLeafVaryingRepresentation p q R S
  let e := bcTwoLeafDeckChange p q R S
  have hRange : ρ.hom.range = Deck T.val := bc_two_leaf_varying_range p q R S
  let hD : DiscreteTopology ρ.hom.range := hRange.symm ▸ T.val.property.1
  let hTF : WP.V5.Local.TorsionFree ρ.hom.range := hRange.symm ▸ T.val.property.2
  have hT : representationImage _ ρ hD hTF = T.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg (fun A : Subgroup PSL2 => (A : Set PSL2)) hRange
  exact ⟨ρ,⟨Subtype.val_injective.comp e.injective,hD,hTF,hT.symm ▸ T.property,
    actual_bc_two_leaf_deck_change_parabolic p q hp hq R S,
    bc_two_leaf_geometric_marking hClassical p q hp hq R S⟩⟩

/-- Read both original words on a single reference marked space. -/
def bcMarkedTwoLeafTracePair (p : ℝ × ℝ) (R : FiniteRealization (actualBCTwoLeafTree p))
    (x : MarkedClass (R := actualBCTwoLeafCofinite p R) R.cusps.peripheral) : ℝ × ℝ :=
  (bcMarkedPhysicalShiftedTrace R.cusps.peripheral
      (bcTwoLeafBasedFold p R 1 * bcTwoLeafBasedFold p R 2) x,
    bcMarkedPhysicalShiftedTrace R.cusps.peripheral
      (bcTwoLeafBasedFold p R 0 * bcTwoLeafBasedFold p R 2) x)

set_option maxHeartbeats 650000 in
-- Compute the two original PSL words in the single reference class.
theorem actual_bc_two_leaf_common_marked_trace_pair
    (hClassical : ClassicalOrientedFiniteEndsMarking)
    (p q : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) (hq : q ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q)) :
    bcMarkedTwoLeafTracePair p R (toMarkedClass (bcTwoLeafVaryingMarked hClassical p q hp hq R S)) =
      bcTwoLeafTracePair (bcAngleLogLambdaRatios q) := by
  let ρ := bcTwoLeafVaryingRepresentation p q R S
  let D := S.geometry.atlas
  let t := actualBCTwoLeafTree q
  let vL := addressVertex (.inl t) [false] (by rfl)
  let vR := addressVertex (.inl t) [true] (by rfl)
  let z := bcTwoLeafTracePair (bcAngleLogLambdaRatios q)
  have hRead (i : Fin 3) : ρ.hom (bcTwoLeafBasedFold p R i) = (bcTwoLeafBasedFold q S i : PSL2) :=
    congrArg Subtype.val (bc_two_leaf_deck_change_fold p q R S i)
  apply Prod.ext
  · change bcPhysicalShiftedTrace (ρ.hom (bcTwoLeafBasedFold p R 1 * bcTwoLeafBasedFold p R 2)) =
      z.1
    rw [map_mul,hRead,hRead]
    change bcPhysicalShiftedTrace (foldGenerator D vL * foldGenerator D vR) = z.1
    have hL := (actual_bc_two_leaf_length_crossing_trace_physical q hq D).1
    change (2 * Real.arcosh ((z.1 - 2) / 2)) =
      physicalLength (foldGenerator D vL * foldGenerator D vR) at hL
    rw [bcPhysicalShiftedTrace,←hL]
    rw [show (2 * Real.arcosh ((z.1 - 2) / 2)) / 2 = Real.arcosh ((z.1 - 2) / 2) by ring]
    have hX : 4 < z.1 := bc_two_leaf_trace_pair_first_gt_four _
    rw [Real.cosh_arcosh (by linarith)]
    ring
  · change bcPhysicalShiftedTrace (ρ.hom (bcTwoLeafBasedFold p R 0 * bcTwoLeafBasedFold p R 2)) =
      z.2
    rw [map_mul,hRead,hRead]
    exact actual_bc_two_leaf_physical_crossing_trace_base q hq D

/-- Distinct original angle parameters yield distinct classes under the
same fixed based-fold marking. This is a statement on actual marked classes. -/
theorem actual_bc_two_leaf_common_marked_parameters_injective
    (hClassical : ClassicalOrientedFiniteEndsMarking) (p q q' : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (hq : q ∈ actualBCTwoLeafOpenCell)
    (hq' : q' ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p))
    (S : FiniteRealization (actualBCTwoLeafTree q))
    (S' : FiniteRealization (actualBCTwoLeafTree q'))
    (h : toMarkedClass (bcTwoLeafVaryingMarked hClassical p q hp hq R S) =
      toMarkedClass (bcTwoLeafVaryingMarked hClassical p q' hp hq' R S')) :
    q = q' := by
  have hTr := congrArg (bcMarkedTwoLeafTracePair p R) h
  rw [actual_bc_two_leaf_common_marked_trace_pair,actual_bc_two_leaf_common_marked_trace_pair]
    at hTr
  exact actual_bc_angle_log_ratios_injOn hq hq'
    (bc_two_leaf_trace_pair_injOn (actual_bc_two_leaf_log_ratios_branch q hq)
      (actual_bc_two_leaf_log_ratios_branch q' hq') hTr)

end WP.V5.Brownian.BC.FiniteForestGeometry
