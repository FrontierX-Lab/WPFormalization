import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeMixedMarking
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedCuffSewing
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp
import Papers.WP.Proof.Local.ActualCutComponentFamily.Relabel

/-! The actual refined native chambers supply the original prescribed
piece tuple with exactly their labelled cusp and physical half-wall order. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource WP.V5.Local.CuspLabels WP.V5.CutComponentFamily
open WP.V5.GenuineChildCut WP.V5.Stage1.CoherentLift WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable {n k : ℕ} (D : MulticurveCutData n k) (c : Fin D.components)

local notation "Cs" => {j : Fin n // D.cuspVertex j = c}
local notation "Bs" => {j : Fin k × Fin 2 // D.edgeVertex j = c}

/-- Separate the actual cusp slots and positive half-wall slots before
restoring the canonical original piece index. -/
def originalPieceCuspWallOrder : Fin (Fintype.card Cs + Fintype.card Bs) ≃ Fin (D.boundaryCount c) :=
  finSumFinEquiv.symm.trans (((Fintype.equivFin Cs).symm.sumCongr (Fintype.equivFin Bs).symm).trans
    (Fintype.equivFin (D.Boundary c)))

theorem originalPieceCuspWallOrder_length (x : Fin k → ℝ) :
    D.boundaryLengths x c ∘ originalPieceCuspWallOrder D c =
      Fin.append (fun _ : Fin (Fintype.card Cs) => 0) (fun j => x ((Fintype.equivFin Bs).symm j).val.1) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have h : (originalPieceCuspWallOrder D c) (Fin.castAdd (Fintype.card Bs) j) =
        Fintype.equivFin (D.Boundary c) (Sum.inl ((Fintype.equivFin Cs).symm j)) := by
      simp [originalPieceCuspWallOrder]; rfl
    simp [h,MulticurveCutData.boundaryLengths]
  · intro j
    have h : (originalPieceCuspWallOrder D c) (Fin.natAdd (Fintype.card Cs) j) =
        Fintype.equivFin (D.Boundary c) (Sum.inr ((Fintype.equivFin Bs).symm j)) := by
      simp [originalPieceCuspWallOrder]; rfl
    simp [h,MulticurveCutData.boundaryLengths]

section Reference

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (κ : Fin k → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "C" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" i:max => GlobalFactory.lift l.group F ((componentEquiv l.group κ hi hs hd hf β).symm i)

set_option maxHeartbeats 1400000 in
-- The literal native and reference deck labels occur in dependent types.
/-- Mark an actual refined original chamber at its canonical prescribed
piece lengths while retaining each actual signed wall and cusp label. -/
theorem original_refined_cut_has_prescribed_marked_piece_of_reference
    (c : Fin (C).components) (R : CofiniteSurfaceGroup)
    (P₀ : PeripheralSystem R.val ((C).boundaryCount c))
    (D₀ : ReferencePants R P₀ ((C).genus c)) :
    let P := reindexPeripheral P₀ (originalPieceCuspWallOrder C c)
    let e := (Fintype.equivFin {j : Fin n // (C).cuspVertex j = c}).symm
    let f := (Fintype.equivFin {j : Fin k × Fin 2 // (C).edgeVertex j = c}).symm
    let Q := orderedNativeMixedCusps Γ l κ hi hs hd hf β c e
    let B := orderedNativeMixedBoundary Γ l κ hi hs hd hf β c f
    ∃ (M : CoreMarking R (cutSurface Γ.val l F (z c)) P Q B)
      (ρ : BorderedWP.MarkedRepresentation P₀
        ((C).boundaryLengths (fun i => Classes.length l.group (κ i)) c)),
      ρ.val = M.representation ∧ BorderedWP.markedImage ρ = cutSurface Γ.val l F (z c) := by
  let E := originalPieceCuspWallOrder C c
  let P := reindexPeripheral P₀ E
  let e := (Fintype.equivFin {j : Fin n // (C).cuspVertex j = c}).symm
  let f := (Fintype.equivFin {j : Fin k × Fin 2 // (C).edgeVertex j = c}).symm
  let x (i : Fin k) := Classes.length l.group (κ i)
  obtain ⟨M,ρ,hM,hImage⟩ := ordered_native_mixed_chamber_marked_point Γ l κ hi hs hd hf β c e f
    R P (reindexReferencePants P₀ E D₀) rfl
  let rho : BorderedWP.MarkedRepresentation P₀ ((C).boundaryLengths x c) :=
    ⟨ρ.val,unindexMixedAdmissible P₀ E ((C).boundaryLengths x c) ρ.val
      ((originalPieceCuspWallOrder_length C c x).symm ▸ ρ.property)⟩
  exact ⟨M,rho,hM,hImage⟩

open OppositeRegluing WP.V5.Stage1.DisjointCarriers WP.V5.Local.FullWordCut WP.V5.ReindexedCut
open WP.V5.Local.BasedCarrier

set_option maxHeartbeats 1400000 in
-- The literal native and reference deck labels occur in dependent types.
/-- The prescribed positive generator of an actual original marked
piece has the true signed boundary axis up to its own chamber deck group. -/
theorem original_refined_prescribed_halfwall_axis_of_reference
    (s : Fin k × Fin 2) (R : CofiniteSurfaceGroup)
    (P₀ : PeripheralSystem R.val ((C).boundaryCount ((C).edgeVertex s))) :
    let c := (C).edgeVertex s
    let P := reindexPeripheral P₀ (originalPieceCuspWallOrder C c)
    let e := (Fintype.equivFin {j : Fin n // (C).cuspVertex j = c}).symm
    let f := (Fintype.equivFin {j : Fin k × Fin 2 // (C).edgeVertex j = c}).symm
    let Q := orderedNativeMixedCusps Γ l κ hi hs hd hf β c e
    let B := orderedNativeMixedBoundary Γ l κ hi hs hd hf β c f
    ∀ (M : CoreMarking R (cutSurface Γ.val l F (z c)) P Q B),
      ∃ d : Deck (cutSurface Γ.val l F (z c)),
        axisSet (M.representation.hom (P₀.generator (prescribedCuffSlot C s.1 s.2))) =
          (fun p : ℍ => (d : PSL2) • p) '' axisLift l.group (κ s.1) (sideDeck l.group κ hi hs hd hf β s.1 s.2) := by
  dsimp only
  let c := (C).edgeVertex s
  let P := reindexPeripheral P₀ (originalPieceCuspWallOrder C c)
  let e := (Fintype.equivFin {j : Fin n // (C).cuspVertex j = c}).symm
  let f := (Fintype.equivFin {j : Fin k × Fin 2 // (C).edgeVertex j = c}).symm
  let Q := orderedNativeMixedCusps Γ l κ hi hs hd hf β c e
  let B := orderedNativeMixedBoundary Γ l κ hi hs hd hf β c f
  intro M
  let j := f.symm ⟨s,rfl⟩
  have hj : f j = ⟨s,rfl⟩ := f.apply_symm_apply _
  have hSlot : (originalPieceCuspWallOrder C c) (Fin.natAdd _ j) = prescribedCuffSlot C s.1 s.2 := by
    have h : (originalPieceCuspWallOrder C c) (Fin.natAdd _ j) =
        Fintype.equivFin ((C).Boundary c) (Sum.inr (f j)) := by
      simp [originalPieceCuspWallOrder,f]; rfl
    rw [h,hj]
    rfl
  have hP : P.generator (Fin.natAdd _ j) = P₀.generator (prescribedCuffSlot C s.1 s.2) :=
    congrArg P₀.generator hSlot
  let hz := GlobalFactory.lift_mem l.group F ((componentEquiv l.group κ hi hs hd hf β).symm c)
  let m := orderedNativeMixedLift Γ l κ hi hs hd hf β c
  let _ : IsCancelSMul m.group ℍ := inferInstanceAs (IsCancelSMul (pieceGroup l.group F (z c)) ℍ)
  let g := sideDeck l.group κ hi hs hd hf β s.1 s.2
  let A := cutLiftPrimitiveAxis l.group F (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
    (z c) hz (κ s.1) (orderedCutEquiv l.group κ hi s.1).property g
    (sideLine_frontier l.group κ hi hs hd hf β s.1 s.2)
  let a := WP.V5.Local.CoreSL.axisToPSL (cutSurface Γ.val l F (z c)) m A
  have h0 : pslConjugateOrInverse a.deck (B.axis j).deck :=
    ordered_native_mixed_boundary_halfwall Γ l κ hi hs hd hf β s f j hj
  have h1 : pslConjugateOrInverse
      (M.equivalence (P₀.generator (prescribedCuffSlot C s.1 s.2))) (B.axis j).deck := by
    rw [←hP]
    exact M.boundary_labels j
  have hA : axisSet (a.deck : PSL2) = axisLift l.group (κ s.1) g := by
    rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
    exact cutLiftAxis_range l.group (κ s.1) g
  change ∃ d : Deck (cutSurface Γ.val l F (z c)),
    axisSet (M.equivalence (P₀.generator (prescribedCuffSlot C s.1 s.2)) : PSL2) =
      (fun p : ℍ => (d : PSL2) • p) '' axisLift l.group (κ s.1) g
  obtain ⟨d,hd | hd⟩ := pslConjugate_trans h0 (pslConjugate_symm h1)
  · refine ⟨d,?_⟩
    rw [hd,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,axisSet_conjugate,hA]
  · refine ⟨d,?_⟩
    rw [hd,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv,axisSet_conjugate,axisSet_inv,hA]

end Reference

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (κ : Fin k → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "C" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "z" i:max => GlobalFactory.lift l.group F ((componentEquiv l.group κ hi hs hd hf β).symm i)

/-- Mark an actual refined original chamber at its canonical prescribed
piece lengths while retaining each actual signed wall and cusp label. -/
theorem original_refined_cut_has_prescribed_marked_piece
    (c : Fin (C).components) (st : ∀ c, Stable ((C).genus c) ((C).boundaryCount c)) :
    let S := W₀.typeData ((C).genus c) ((C).boundaryCount c) (st c)
    let P := reindexPeripheral S.referencePeripheral (originalPieceCuspWallOrder C c)
    let e := (Fintype.equivFin {j : Fin n // (C).cuspVertex j = c}).symm
    let f := (Fintype.equivFin {j : Fin k × Fin 2 // (C).edgeVertex j = c}).symm
    let Q := orderedNativeMixedCusps Γ l κ hi hs hd hf β c e
    let B := orderedNativeMixedBoundary Γ l κ hi hs hd hf β c f
    ∃ (M : CoreMarking S.reference (cutSurface Γ.val l F (z c)) P Q B)
      (ρ : PieceRepresentation W₀ C st (fun i => Classes.length l.group (κ i)) c),
      ρ.val = M.representation ∧ BorderedWP.markedImage ρ = cutSurface Γ.val l F (z c) := by
  let S := W₀.typeData ((C).genus c) ((C).boundaryCount c) (st c)
  exact original_refined_cut_has_prescribed_marked_piece_of_reference
    Γ l κ hi hs hd hf β c S.reference S.referencePeripheral S.pants

open OppositeRegluing WP.V5.Stage1.DisjointCarriers WP.V5.Local.FullWordCut WP.V5.ReindexedCut
open WP.V5.Local.BasedCarrier

/-- The prescribed positive generator of an actual original marked
piece has the true signed boundary axis up to its own chamber deck group. -/
theorem original_refined_prescribed_halfwall_axis
    (st : ∀ c, Stable ((C).genus c) ((C).boundaryCount c)) (s : Fin k × Fin 2) :
    let c := (C).edgeVertex s
    let S := W₀.typeData ((C).genus c) ((C).boundaryCount c) (st c)
    let P := reindexPeripheral S.referencePeripheral (originalPieceCuspWallOrder C c)
    let e := (Fintype.equivFin {j : Fin n // (C).cuspVertex j = c}).symm
    let f := (Fintype.equivFin {j : Fin k × Fin 2 // (C).edgeVertex j = c}).symm
    let Q := orderedNativeMixedCusps Γ l κ hi hs hd hf β c e
    let B := orderedNativeMixedBoundary Γ l κ hi hs hd hf β c f
    ∀ (M : CoreMarking S.reference (cutSurface Γ.val l F (z c)) P Q B),
      ∃ d : Deck (cutSurface Γ.val l F (z c)),
        axisSet (M.representation.hom (S.referencePeripheral.generator (prescribedCuffSlot C s.1 s.2))) =
          (fun p : ℍ => (d : PSL2) • p) '' axisLift l.group (κ s.1) (sideDeck l.group κ hi hs hd hf β s.1 s.2) := by
  let c := (C).edgeVertex s
  let S := W₀.typeData ((C).genus c) ((C).boundaryCount c) (st c)
  exact original_refined_prescribed_halfwall_axis_of_reference
    Γ l κ hi hs hd hf β s S.reference S.referencePeripheral

#print axioms original_refined_prescribed_halfwall_axis

#print axioms originalPieceCuspWallOrder_length
#print axioms original_refined_cut_has_prescribed_marked_piece

end WP.V5.BoundaryRelabelProposal
