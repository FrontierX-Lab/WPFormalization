import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourEndedNativeChamberWaist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourEndedAmbientMeasuredChart
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMarkedDisjointPhysicalTwists
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalMeasuredAmbientCuffChange
import Papers.WP.Proof.Local.CutNielsen.Classical
import Papers.WP.Proof.Local.CutTree.ComponentConvexity

/-! Read both exact local waist markings in the same actual based
chamber and preserve the measure using the original shared period words. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CoreCover WP.V5.Local.CoreMarking WP.V5.Local.CuspLabels
open WP.V5.Local.Statements WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.ReindexedCut WP.V5.Stage1.CoherentLift

private def castPhysicalCutSides {Γ : SurfaceGroup} {a b : PSLAxis Γ}
    (h : a = b) (A : CutSides a) : CutSides b := h ▸ A

private theorem castPhysicalCutSides_mem {Γ : SurfaceGroup} {a b : PSLAxis Γ}
    (h : a = b) (A : CutSides a) (d : Deck Γ) (s : Bool) :
    (d ∈ FN.componentStabilizer b
        (if s then (castPhysicalCutSides h A).right else (castPhysicalCutSides h A).left) ↔
      d ∈ FN.componentStabilizer a (if s then A.right else A.left)) ∧
    (d ∈ FN.componentStabilizer b
        (if s then (castPhysicalCutSides h A).left else (castPhysicalCutSides h A).right) ↔
      d ∈ FN.componentStabilizer a (if s then A.left else A.right)) := by
  subst b
  exact ⟨Iff.rfl,Iff.rfl⟩

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n m a k : ℕ} (st : Stable g n)

local notation "AmbientRef" => (W.typeData g n st).reference
local notation "P" => (W.typeData g n st).referencePeripheral

local notation "Chamber" K:max c:max => componentSurface (AmbientRef).val K c

include J in
/-- A literal four-ended chamber containing both original primitive lift
axes supplies an actual measurable replacement chart. -/
theorem native_measured_elementary_cuff_change
    (K : Fin m → PSLAxis (W.typeData g n st).reference.val)
    (c : Vertex (W.typeData g n st).reference.val K)
    (l : SL2Lift (Deck (AmbientRef).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hs : Stable 0 4)
    (l₁ : SL2Lift (Deck (W.typeData 0 4 hs).reference.val))
    [DiscreteTopology l₁.group] [IsCancelSMul l₁.group ℍ]
    {Z : Set (Fin n)} (L : LengthFace n Z) {D E : ReferencePants AmbientRef P g}
    (C₀ : MeasurablePhysicalFNCoordinates D L.val) (i : Fin (pantsDimension g n))
    (hTrace : ∀ j : {j // j ≠ i}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (hK : IsSimpleCut (AmbientRef).val K)
    (hD : IsSimpleCut (AmbientRef).val (Fin.snoc K (D.axis i) : Fin (m+1) → PSLAxis (AmbientRef).val))
    (hE : IsSimpleCut (AmbientRef).val (Fin.snoc K (E.axis i) : Fin (m+1) → PSLAxis (AmbientRef).val))
    (hDInside : range (D.axis i).axis ⊆ componentRegion (AmbientRef).val K c)
    (hEInside : range (E.axis i).axis ⊆ componentRegion (AmbientRef).val K c)
    (hAway : ∀ j : {j // j ≠ i}, componentRegion (AmbientRef).val K c ⊆ cutComplement (D.axis j.val))
    (e : Fin (a+k) ≃ Fin 4)
    {Γ : SurfaceGroup} (hSurface : Γ = Chamber K c) (hSub : Deck Γ ≤ Deck (AmbientRef).val)
    {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
    (M : CoreMarking (W.typeData 0 4 hs).reference Γ
      (reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e) Q B)
    (label : Fin a → Fin n) (cuff : Fin k → {j // j ≠ i})
    (hLabel : ∀ j : Fin a, pslConjugateOrInverse ((P).generator (label j))
      (markedChamberDeckEmbedding (R := AmbientRef) M hSub
        ((reindexPeripheral (W.typeData 0 4 hs).referencePeripheral e).generator (Fin.castAdd k j))))
    (hCuff : ∀ j : Fin k, pslConjugateOrInverse (D.axis (cuff j).val).deck
      (Subgroup.inclusion hSub (B.axis j).deck))
    : Nonempty (MeasurablePhysicalFNCoordinates E L.val) := by
  classical
  subst Γ
  let U := componentRegion (AmbientRef).val K c
  have hCore : interior (coreDomain (Deck (Chamber K c))) = U := by
    change interior (coreDomain (Chamber K c).val.group) = _
    rw [coreDomain_eq_componentClosure (AmbientRef).val K c hK (AmbientRef).property
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification _)]
    exact interior_closure_componentRegion (AmbientRef).val K c
  have hUNon : U.Nonempty := componentRegion_nonempty (AmbientRef).val K c
  have hNon : (interior (coreDomain (Deck (Chamber K c)))).Nonempty := hCore.symm ▸ hUNon
  have hU : IsPreconnected U := by
    obtain ⟨p,hp⟩ := ConnectedComponents.surjective_coe c
    change IsPreconnected (componentRegion (AmbientRef).val K c)
    rw [componentRegion_eq_componentIn (AmbientRef).val K c p hp]
    exact isPreconnected_connectedComponentIn
  have hInvariant (d : Deck (Chamber K c)) (p : ℍ) (hp : p ∈ U) : (d : PSL2) • p ∈ U := by
    obtain ⟨g,hg,hEq⟩ := Subgroup.mem_map.mp d.property
    have he := (mem_componentStabilizer_iff_region (AmbientRef).val K c g).mp hg
    rw [←hEq]
    change (g : PSL2) • p ∈ componentRegion (AmbientRef).val K c
    rw [←he]
    exact ⟨p,hp,rfl⟩
  let j : Fin (pantsDimension 0 4) := ⟨0,by decide⟩
  have hSnocD : D.axis i = ((Fin.snoc K (D.axis i) : Fin (m+1) → PSLAxis (AmbientRef).val) (Fin.last m)) := by
    rw [Fin.snoc_last]
  have hSnocE : E.axis i = ((Fin.snoc K (E.axis i) : Fin (m+1) → PSLAxis (AmbientRef).val) (Fin.last m)) := by
    rw [Fin.snoc_last]
  let E₀ := castPhysicalCutSides hSnocD (D.sides i)
  let E₁ := castPhysicalCutSides hSnocE (E.sides i)
  obtain ⟨σ₀,r₀,s₀,b₀,hs₀,hDeck₀,hLeft₀,hRight₀⟩ :=
    original_four_ended_stock_waist_on_native_chamber K c W hs l₁ e M (D.axis i) E₀ hD hDInside
      (hCore.symm ▸ hDInside) j
  let e₀ := e.trans σ₀.symm
  let M₀ := original_chamber_marking_precompose_cuff_relabel e M r₀
  obtain ⟨σ₁,r₁,s₁,b₁,hs₁,hDeck₁,hLeft₁,hRight₁⟩ :=
    original_four_ended_stock_waist_on_native_chamber K c W hs l₁ e₀ M₀ (E.axis i) E₁ hE hEInside
      (hCore.symm ▸ hEInside) j
  let hLabel₀ (j : Fin a) := pslConjugate_trans (hLabel j)
    (original_chamber_precomposed_peripheral_words e M hSub r₀ (Fin.castAdd k j))
  choose f hCont hZero hAdd hPhys hRead using fun j =>
    original_bordered_joint_physical_waist_action W J st (L := L.val) E j l
  have hExist rho j t := (hPhys j rho t).imp (fun _ h => h.1)
  have hRead' rho tau j t := hRead j rho tau t
  have hComm (j : {j // j ≠ i}) x t u :=
    original_marked_disjoint_physical_twists_commute W J st E f hExist hRead' j.val i j.property x t u
  obtain ⟨C₁⟩ := original_ambient_physical_chart_of_four_ended_chamber J hs L l C₀ i hTrace
    e₀ M₀ hSub hNon r₁ label cuff hLabel₀ hCuff U hU hUNon hAway
    (fun d p hp => hInvariant (M₀.equivalence d) p hp) j s₀ s₁ hs₀ hs₁ b₀ b₁
    hDeck₀
    (fun d hd => (castPhysicalCutSides_mem hSnocD (D.sides i) _ b₀).1.mp (hLeft₀ d hd))
    (fun d hd => (castPhysicalCutSides_mem hSnocD (D.sides i) _ b₀).2.mp (hRight₀ d hd))
    hDeck₁
    (fun d hd => (castPhysicalCutSides_mem hSnocE (E.sides i) _ b₁).1.mp (hLeft₁ d hd))
    (fun d hd => (castPhysicalCutSides_mem hSnocE (E.sides i) _ b₁).2.mp (hRight₁ d hd))
    f hExist hRead' (hCont i).measurable (hZero i) (hAdd i) hComm
  exact ⟨C₁⟩

#print axioms native_measured_elementary_cuff_change

end WP.V5.BoundaryRelabelProposal
