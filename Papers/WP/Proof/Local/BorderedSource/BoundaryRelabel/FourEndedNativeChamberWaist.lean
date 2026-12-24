import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourEndedNativeCuffMatching
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberAmbientWaistLift
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualChamberCoreMarkingRelabel
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualInternalChamberReferenceAxis
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedChamberCuffComparison

/-! Fit the stock waist and both of its original side stabilizers to
a prescribed actual axis internal to the selected four-ended chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.ReindexedCut
open WP.V5.Local.CoreCover WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier WP.V5.Local.CutNielsen
open WP.V5.Local.CosetUnfolding WP.V5.Local.CuspLabels WP.V5.Local.Statements WP.V5.Stage1.CoherentLift

private theorem reversed_native_axis_simple
    {Γ : SurfaceGroup} (b : PSLAxis Γ)
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period)) :
    InjOn (projection Γ ∘ (signedTranslatedPSLAxis b 1 true).axis) (Ico 0 b.period) := by
  let t₀ (t : ℝ) := if t = 0 then 0 else b.period-t
  have hT (t : ℝ) (ht : t ∈ Ico 0 b.period) : t₀ t ∈ Ico 0 b.period := by
    by_cases h : t = 0
    · simp [t₀,h,b.period_pos]
    · simp only [t₀,h,ite_false,mem_Ico]
      exact ⟨sub_nonneg.mpr ht.2.le,sub_lt_self _ (lt_of_le_of_ne ht.1 (Ne.symm h))⟩
  have hProj (t : ℝ) : projection Γ (b.axis (t₀ t)) = projection Γ (b.axis (-t)) := by
    by_cases h : t = 0
    · simp [h,t₀]
    · rw [show t₀ t = -t+b.period by simp only [t₀,h,ite_false]; ring, ←b.translates]
      exact projection_smul Γ b.deck (b.axis (-t))
  intro x hx y hy he
  have hRev : projection Γ (b.axis (-x)) = projection Γ (b.axis (-y)) := by
    change projection Γ ((↑(1 : Deck Γ) : PSL2) • b.axis (-x)) =
      projection Γ ((↑(1 : Deck Γ) : PSL2) • b.axis (-y)) at he
    simpa only [Subgroup.coe_one,one_smul] using he
  have hEq : t₀ x = t₀ y := hb (hT x hx) (hT y hy) ((hProj x).trans (hRev.trans (hProj y).symm))
  by_cases hX : x = 0 <;> by_cases hY : y = 0
  · exact hX.trans hY.symm
  · simp only [t₀,hX,hY,ite_true,ite_false] at hEq
    linarith [hy.2]
  · simp only [t₀,hX,hY,ite_true,ite_false] at hEq
    linarith [hx.2]
  · simp only [t₀,hX,hY,ite_false] at hEq
    linarith

universe u v w
variable {Ψ : PsiTheory} {G₀ : WeilPeterssonGeometry.{u,v} Ψ}
  {H₀ : HyperbolicCurveGeometry.{u,v,w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {SB : SourceBundle A₀ hc}

variable {Γ : SurfaceGroup} {m a k : ℕ}
  (A : Fin m → PSLAxis Γ) (c : Vertex Γ A)
  (W : ClassicalWPSource SB) (hs : Stable 0 4)

local notation "R" => (W.typeData 0 4 hs).reference
local notation "P" => (W.typeData 0 4 hs).referencePeripheral
local notation "D" => (W.typeData 0 4 hs).pants
local notation "S" => componentSurface Γ A c
private def fourEndedChamberDeckInclusion : Deck (S) →* Deck Γ :=
  Subgroup.inclusion (subgroupPSL_le Γ (CutTree.componentStabilizer Γ A c))

local notation "inclDeck" => fourEndedChamberDeckInclusion A c

/-- Choose a marking of the literal closed chamber in which its prescribed
true ambient waist is the stock local waist, including both based side maps. -/
theorem original_four_ended_stock_waist_on_native_chamber
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (e : Fin (a+k) ≃ Fin 4) {Q : PeripheralSystem S a} {B : BoundarySystem S k}
    (M : CoreMarking R S (reindexPeripheral P e) Q B)
    (p : PSLAxis Γ) (E : CutSides ((Fin.snoc A p : Fin (m+1) → PSLAxis Γ) (Fin.last m)))
    (hSimple : IsSimpleCut Γ (Fin.snoc A p : Fin (m+1) → PSLAxis Γ))
    (hInside : range p.axis ⊆ componentRegion Γ A c)
    (hCore : range p.axis ⊆ interior (coreDomain (Deck S)))
    (j : Fin (pantsDimension 0 4)) :
    ∃ (σ : Equiv.Perm (Fin 4)) (r : PeripheralRelabelling P σ) (s : ℤ) (flip : Bool),
      (s = 1 ∨ s = -1) ∧
      let M' := original_chamber_marking_precompose_cuff_relabel e M r
      inclDeck (M'.equivalence ((D).axis j).deck) = p.deck^s ∧
      (∀ d ∈ FN.componentStabilizer ((D).axis j) ((D).sides j).left,
        inclDeck (M'.equivalence d) ∈
          FN.componentStabilizer _ (if flip then E.right else E.left)) ∧
      (∀ d ∈ FN.componentStabilizer ((D).axis j) ((D).sides j).right,
        inclDeck (M'.equivalence d) ∈
          FN.componentStabilizer _ (if flip then E.left else E.right)) := by
  have hP : InjOn (projection Γ ∘ p.axis) (Ico 0 p.period) := by
    unfold Function.comp
    simpa only [Fin.snoc_last] using hSimple.1 (Fin.last m)
  obtain ⟨b,hbAxis,_,hbDeck,hbSimple⟩ := original_based_chamber_waist_same_primitive Γ A c p hP hInside
  have hbCore : range b.axis ⊆ interior (coreDomain (Deck S)) := hbAxis.symm ▸ hCore
  obtain ⟨d,hdDeck,hdSimple⟩ := original_chamber_core_marking_pulls_back_simple_waist M b hbSimple
    (original_core_interior_axis_is_nonperipheral B b hbCore)
  obtain ⟨σ,r,s,hsSign,hMatch,_⟩ := original_four_ended_native_cuff_matching W R P D l
    ((D).axis j) d ((D).simple j) hdSimple
  let M' := original_chamber_marking_precompose_cuff_relabel e M r
  have hDeck : M'.equivalence ((D).axis j).deck = b.deck^s := by
    rw [original_chamber_precomposed_cuff_word e M r _ _ s hMatch,hdDeck,M.equivalence.apply_symm_apply]
  have hAmb : inclDeck (M'.equivalence ((D).axis j).deck) = p.deck^s := by
    change inclDeck b.deck = p.deck at hbDeck
    rw [hDeck,map_zpow,hbDeck]
  let b' := signedTranslatedPSLAxis b 1 (decide (s = -1))
  have hB' : b'.deck = M'.equivalence ((D).axis j).deck := by
    rw [hDeck]
    rcases hsSign with he | he
    · simp [b',signedTranslatedPSLAxis,he]
    · simp [b',signedTranslatedPSLAxis,he]
  have hB'Axis : range b'.axis = range p.axis := by
    rw [signedTranslatedPSLAxis_range,hbAxis]
    simp only [Subgroup.coe_one,one_smul,image_id']
  have hB'Simple : InjOn (projection S ∘ b'.axis) (Ico 0 b'.period) := by
    change InjOn (projection S ∘ b'.axis) (Ico 0 b.period)
    rcases hsSign with he | he
    · simpa [b', signedTranslatedPSLAxis, he] using hbSimple
    · simpa only [b',he,decide_true] using reversed_native_axis_simple b hbSimple
  obtain ⟨flip,hL,hR⟩ := original_straightened_chamber_waist_word_embeddings Γ A c
    ((D).axis j) ((D).sides j) b' p M'.equivalence E hSimple ((D).simple j) hB'Simple
    hB' hB'Axis hInside M'.plane M'.oriented M'.equivariant
  exact ⟨σ,r,s,flip,hsSign,hAmb,hL,hR⟩

#print axioms original_four_ended_stock_waist_on_native_chamber

end WP.V5.BoundaryRelabelProposal
