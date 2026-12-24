import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedPrescribedPieces
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberMixedRestriction
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes

/-! The exact ambient words of the labelled physical ends of the fixed
reference cut chambers. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CuspLabels WP.V5.Local.CutTree WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "hz[" c "]" => GlobalFactory.lift_mem l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl

/-- The actual mixed boundary generator on either labelled shore is
conjugate up to orientation to the exact ambient primitive word. The
conjugating element is in the ambient reference deck group. -/
theorem original_reference_chamber_boundary_word (s : Fin r × Fin 2) {b : ℕ}
    (f : Fin b ≃ {t : Fin r × Fin 2 // (D).edgeVertex t = (D).edgeVertex s})
    (j : Fin b) (hj : f j = ⟨s,rfl⟩) :
    let c := (D).edgeVertex s
    pslConjugateOrInverse (nativeReferencePSLAxis R.val l (κ s.1)).deck
      (Subgroup.inclusion (hSub[c]) ((orderedNativeMixedBoundary R l κ hi hs hd hf β c f).axis j).deck) := by
  let c := (D).edgeVertex s
  let d := OppositeRegluing.sideDeck l.group κ hi hs hd hf β s.1 s.2
  let A := cutLiftPrimitiveAxis l.group F (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
    (z[c]) (hz[c]) (κ s.1) (orderedCutEquiv l.group κ hi s.1).property d
    (OppositeRegluing.sideLine_frontier l.group κ hi hs hd hf β s.1 s.2)
  let a := WP.V5.Local.CoreSL.axisToPSL (Γ[c]) (m[c]) A
  let u := (nativeReferencePSLAxis R.val l (κ s.1)).deck
  have hAxis : Subgroup.inclusion (hSub[c]) a.deck = l.equivalence (cutLiftGenerator l.group (κ s.1) d) := by
    apply Subtype.ext
    change (a.deck : PSL2) = (l.equivalence (cutLiftGenerator l.group (κ s.1) d) : PSL2)
    let y : (m[c]).group := ⟨cutLiftGenerator l.group (κ s.1) d,
      cutLiftGenerator_mem_pieceGroup l.group F (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
        (z[c]) (hz[c]) (κ s.1) (orderedCutEquiv l.group κ hi s.1).property d
        (OppositeRegluing.sideLine_frontier l.group κ hi hs hd hf β s.1 s.2)⟩
    have ha : a.deck = (m[c]).equivalence y := by
      change (m[c]).equivalence ((deckEquiv (m[c]).group).symm ((deckEquiv (m[c]).group) y)) = _
      rw [(deckEquiv (m[c]).group).symm_apply_apply]
    rw [ha, ← (m[c]).projects, ← l.projects]
  have hLocal : pslConjugateOrInverse a.deck
      ((orderedNativeMixedBoundary R l κ hi hs hd hf β c f).axis j).deck :=
    ordered_native_mixed_boundary_halfwall R l κ hi hs hd hf β s f j hj
  have hAmbient : pslConjugateOrInverse u (Subgroup.inclusion (hSub[c]) a.deck) := by
    refine ⟨l.equivalence d, Or.inl ?_⟩
    rw [hAxis,cutLiftGenerator,map_mul,map_mul,map_inv]
    rfl
  exact pslConjugate_trans hAmbient (pslConjugate_inclusion (hSub[c]) hLocal)

/-- The same original boundary-word formula in the order of an arbitrary
fixed chamber, including two occurrences of a cuff at the same vertex. -/
theorem original_reference_chamber_ordered_boundary_word
    (c : Fin (D).components) {b : ℕ} (f : Fin b ≃ {t : Fin r × Fin 2 // (D).edgeVertex t = c})
    (j : Fin b) :
    pslConjugateOrInverse (nativeReferencePSLAxis R.val l (κ (f j).val.1)).deck
      (Subgroup.inclusion (hSub[c]) ((orderedNativeMixedBoundary R l κ hi hs hd hf β c f).axis j).deck) := by
  have h (s : Fin r × Fin 2) (hc : (D).edgeVertex s = c) (hj : (f j).val = s) :
      pslConjugateOrInverse (nativeReferencePSLAxis R.val l (κ s.1)).deck
        (Subgroup.inclusion (hSub[c]) ((orderedNativeMixedBoundary R l κ hi hs hd hf β c f).axis j).deck) := by
    subst c
    exact original_reference_chamber_boundary_word R l κ hi hs hd hf β s f j (Subtype.ext hj)
  exact h (f j).val (f j).property rfl

end WP.V5.GenuineChildCut
