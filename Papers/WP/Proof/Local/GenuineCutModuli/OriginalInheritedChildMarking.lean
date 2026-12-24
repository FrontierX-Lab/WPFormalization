import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNestedStockIsomorphism
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInheritedFineCutOverlap
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedChildFibre
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildMarkingAdaptation
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberMarkingSurfaceTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildFineChamberTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberReferenceFineCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberMarkedWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientCutDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildPantsDescriptors
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundaryIndexInverse

/-! Adapt the original stock marking of each exact measured child to
the chamber's actual inherited internal cuff words. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CoreMarking WP.V5.Local.CuspLabels
open WP.V5.Local.Statements (pantsDimension)
open WP.V5.Local.MarkedReference WP.V5.Local.WPSource WP.V5.BoundaryRelabelProposal WP.V5.ActualCutFibre
open WP.V5.Local.BorderedSource (pslConjugateOrInverse_map)
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut (ambientComponentImage)
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {WPG : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} WPG} {Ambient : AmbientRealization H}
  {hc : CompleteAmbient Ambient} {SB : SourceBundle Ambient hc} (W : ClassicalWPSource SB)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r k : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (ι : Fin k ↪ Fin r) (D : MulticurveCutData n k) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "Γ" => R.val
local notation "full" => nativeReferencePSLAxis Γ l ∘ κ
local notation "kept" => nativeReferencePSLAxis Γ l ∘ (κ ∘ ι)
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "F" => cutData l.group κ hi hs hd hf β
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "Q" => cutData l.group (κ ∘ ι) gi gs gd hf β
local notation "B" => nativeOrderedCutGluing l.group κ hi hs hd hf β ι
local notation "T" => originalChildPantsDescriptor W D st
local notation "q" c:max => pantsDimension (D.genus c) (D.boundaryCount c)
local notation "S" c:max => W.typeData (D.genus c) (D.boundaryCount c) (st c)
local notation "C" => D.refineByChildren (T)
local notation "m" => k + Fintype.card (D.ChildEdges (k := fun c => q c))
local notation "E" => orderedCut l.group (κ ∘ ι)
local notation "z" c:max => FiniteCut.GlobalFactory.lift l.group E ((componentEquiv l.group (κ ∘ ι) gi gs gd hf β).symm c)
local notation "V" c:max => originalNativeRegluingChamber R l P (κ ∘ ι) gi gs gd hf c
local notation "U" c:max => CutTree.componentRegion Γ kept (V c)
local notation "G" c:max => componentSurface Γ kept (V c)
local notation "G₀" c:max => cutSurface Γ l E (z c)
local notation "L" c:max => orderedNativeMixedLift R l (κ ∘ ι) gi gs gd hf β c
local notation "J" c:max => Subgroup.inclusion (subgroupPSL_le Γ (CutTree.componentStabilizer Γ kept (V c)))
local notation "hSub" c:max => original_finite_cut_deck_inclusion R l E (z c) (G₀ c) (L c) rfl
local notation "ce" c:max => (Fintype.equivFin {j : Fin n // (Q).cuspVertex j = c}).symm
local notation "be" c:max => (Fintype.equivFin {i : Fin k × Fin 2 // (Q).edgeVertex i = c}).symm
local notation "PC" c:max => orderedNativeMixedCusps R l (κ ∘ ι) gi gs gd hf β c (ce c)
local notation "PB" c:max => orderedNativeMixedBoundary R l (κ ∘ ι) gi gs gd hf β c (be c)

/-- Changing the index of the full refinement does not change the
numbered child vertex read on the existing rank equality. -/
theorem original_refined_vertex_rank_cast {s : ℕ} (h : m = s)
    (hSize : (h ▸ C).components = (C).components) :
    D.refinedRankComponentEquiv (T) h = finCongr hSize := by
  subst s
  rfl

/-- A fixed original chamber marking can be changed within the same
labelled source to align all of its stock axes with the inherited axes. -/
theorem exists_original_inherited_child_marking
    (A : (Q).Isomorphism D) (h : m = r) (e : Fin r ≃ Fin r)
    (I : (F).Isomorphism ((h ▸ C).reindexFineCuffs e))
    (slot : Fin r ≃ Fin k ⊕ D.ChildEdges (k := fun c => q c))
    (hSlot : slot = e.trans ((finCongr h).symm.trans (D.refinedEdgeIndex (k := fun c => q c))))
    (hKeep : ∀ i, slot (ι i) = Sum.inl i)
    (hParent : ∀ v, A.vertexEquiv ((B).vertexMap v) = (D.adaptedChildVertexEquiv (T) F h e I v).1)
    (hFlip : ∀ i, A.flip i = I.flip (ι i))
    (hTrace : ∀ (t : Fin D.components) (i : Fin (q t)),
      Classes.trace l.group (κ (slot.symm (Sum.inr ⟨t,i⟩))) ⊆
        ambientComponentImage l.group E (z (A.vertexEquiv.symm t)))
    (c : Fin (Q).components)
    (M : CoreMarking (S (A.vertexEquiv c)).reference (G₀ c)
      (reindexPeripheral (S (A.vertexEquiv c)).referencePeripheral
        ((originalPieceCuspWallOrder Q c).trans (A.boundaryIndexEquiv c))) (PC c) (PB c)) :
    let t := A.vertexEquiv c
    let ρ (i : Fin (q t)) := slot.symm (Sum.inr ⟨t,i⟩)
    ∃ (M' : CoreMarking (S t).reference (G₀ c)
        (reindexPeripheral (S t).referencePeripheral
          ((originalPieceCuspWallOrder Q c).trans (A.boundaryIndexEquiv c))) (PC c) (PB c))
      (b : Fin (q t) → PSLAxis (G c)) (d : Fin (q t) → l.group),
      IsSimpleCut (G c) b ∧ (∀ i, range (b i).axis ⊆ U c) ∧
      (∀ i, (b i).deck.val = (l.equivalence (d i *
        (deckEquiv l.group).symm (Classes.representative l.group (κ (ρ i))).deck * (d i)⁻¹) : PSL2)) ∧
      ∀ i, pslConjugateOrInverse
        ((M'.equalSurface (original_native_regluing_chamber_surface R l P (κ ∘ ι) gi gs gd hf c)).equivalence
          ((S t).pants.axis i).deck) (b i).deck := by
  intro t ρ
  let S₀ := S t
  let R₀ := S₀.reference
  let P₀ := S₀.referencePeripheral
  let l₀ := classicalLift (Deck R₀.val) R₀.val.property.2
  let _ : DiscreteTopology l₀.group := classicalLift_discrete (Deck R₀.val) R₀.val.property.2
  let _ : IsCancelSMul l₀.group ℍ := classicalLift_free (Deck R₀.val) R₀.val.property.2
  let a₀ := S₀.pants.axis
  let ha₀ : IsSimpleCut R₀.val a₀ := ⟨S₀.pants.simple,S₀.pants.disjoint⟩
  let A₀ := actualReferencePantsCut R₀ l₀ P₀ S₀.pants
  let α := prescribedNativeTuple R₀.val l₀ a₀
  let hα := prescribedNativeTuple_simple_disjoint R₀.val l₀ a₀ ha₀
  let β₀ := peripheralCuspClassEquiv R₀.val l₀ P₀
  let hf₀ := actual_reference_native_finite_area R₀ l₀
  let hDeck := original_native_regluing_chamber_surface R l P (κ ∘ ι) gi gs gd hf c
  let M₀ := M.equalSurface hDeck
  let f := M₀.equivalence
  let inside (t : Fin D.components) (i : Fin (q t)) := slot.symm (Sum.inr ⟨t,i⟩)
  let ed : Fin (q t) ↪ Fin r := ⟨ρ,fun i j hij =>
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj (slot.symm.injective hij))).2⟩
  obtain ⟨b,d,hb,hbIn,hWall,hWord,hCoarse,hCut⟩ :=
    exists_original_inherited_native_fine_overlap R l P κ hi hs hd hf ι A.vertexEquiv (fun c => q c)
      slot hKeep hTrace c
  have hCore (i : Fin (q t)) : range (b i).axis ⊆ interior (CoreCover.coreDomain (Deck (G c))) :=
    original_native_regluing_chamber_interior_core R l P κ hi hs hd hf ι c ▸ hbIn i
  obtain ⟨a,ha,hPull⟩ := original_chamber_core_marking_pulls_back_simple_cut M₀ b hb
    (fun i j => original_core_interior_axis_is_nonperipheral (hDeck ▸ PB c) (b i) (hCore i) j)
  have hPush (i : Fin (q t)) : (b i).deck = f (a i).deck := by
    change (b i).deck = M₀.equivalence (a i).deck
    rw [hPull i,M₀.equivalence.apply_symm_apply]
  obtain ⟨E₀,hE,hIncident⟩ := exists_original_relative_fine_chamber_transport R₀.val (G c) a b ha hb
    f hPush R₀.property.2 M₀.plane M₀.oriented M₀.equivariant
  have hMeet := original_relative_fine_chamber_meets_coarse_all_ranks Γ kept (V c) b hb hbIn
  obtain ⟨read,hRead⟩ := exists_original_nested_numbered_vertex_equiv R l P κ hi hs hd hf ι c b hb hCut hMeet
  have hShape := D.adapted_child_slot_indices h e slot hSlot
  obtain ⟨target,hTargetEnd,hTargetSide⟩ := exists_original_adapted_child_fibre_equiv Q D F (T) A ι B
    h e I inside (fun j => by
      rw [show (ι j : Fin r) = slot.symm (Sum.inl j) from slot.eq_symm_apply.mpr (hKeep j),hShape.1 j,
        Equiv.apply_symm_apply]) hShape.2 hParent hFlip c
  let idx := (A.boundaryEquiv c).trans (Fintype.equivFin (D.Boundary t))
  have hIndex (j : (Q).Boundary c) : idx j = A.boundaryIndexEquiv c (Fintype.equivFin ((Q).Boundary c) j) :=
    (congrArg (fun v => idx v) ((Fintype.equivFin ((Q).Boundary c)).symm_apply_apply j)).symm
  have hEmbedding (x : Deck R₀.val) : (J c) (f x) = markedChamberDeckEmbedding M (hSub c) x := by
    apply Subtype.ext
    change ((M.equalSurface hDeck).equivalence x : PSL2) = (M.equivalence x : PSL2)
    simp only [CoreMarking.equalSurface_equivalence,MulEquiv.trans_apply,equalSurfaceDeck_coe]
  have hCusps (j : {j : Fin n // (Q).cuspVertex j = c}) :
      pslConjugateOrInverse (P.generator j.val) ((J c) (f (P₀.generator (idx (Sum.inl j))))) := by
    rw [hIndex,hEmbedding]
    exact original_reference_marked_chamber_cusp_word_reindex R l (κ ∘ ι) gi gs gd hf P c
      (A.boundaryIndexEquiv c) P₀ M j
  have hEnds (s : {s : Fin k × Fin 2 // (Q).edgeVertex s = c}) :
      ∃ d' : Deck (G c), pslConjugateOrInverse (f (P₀.generator (idx (Sum.inr s)))) d' ∧
        (d' : PSL2) = ((l.equivalence
          (FiniteCut.OppositeRegluing.sideDeck l.group (κ ∘ ι) gi gs gd hf β s.val.1 s.val.2) *
          (full (ι s.val.1)).deck * (l.equivalence
          (FiniteCut.OppositeRegluing.sideDeck l.group (κ ∘ ι) gi gs gd hf β s.val.1 s.val.2))⁻¹ : Deck Γ) : PSL2) := by
    rw [hIndex]
    obtain ⟨s,hs⟩ := s
    subst c
    obtain ⟨d',hConv,hFrame⟩ := original_reference_stock_cusp_to_halfwall R l (κ ∘ ι) gi gs gd hf β s
      P₀ (A.boundaryIndexEquiv _) M
    refine ⟨equalSurfaceDeck hDeck d',?_ , (equalSurfaceDeck_coe _ _).trans hFrame⟩
    simpa only [f,M₀,CoreMarking.equalSurface_equivalence,MulEquiv.trans_apply] using
      (pslConjugateOrInverse_map (equalSurfaceDeck hDeck) hConv)
  let _ : DiscreteTopology (Deck (G c)) := (G c).property.1
  let l_c := classicalLift (Deck (G c)) (G c).property.2
  let _ : DiscreteTopology l_c.group := classicalLift_discrete (Deck (G c)) (G c).property.2
  let _ : IsCancelSMul l_c.group ℍ := classicalLift_free (Deck (G c)) (G c).property.2
  obtain ⟨iso⟩ := original_inherited_stock_isomorphism_from_labelled_fibre R l P κ hi hs hd hf ι R₀ l₀
    (st t) P₀ S₀.pants a ha c b hb f E₀ hE hPush hIncident l_c ed (fun i => l.equivalence (d i))
    hWall hbIn hCoarse hCut read Subtype.val hRead ((T) t) target
    (fun v => ((original_child_pants_descriptor_properties W D st t).2.1 v).1)
    idx hCusps hEnds hTargetEnd (fun i => I.flip (inside t i)) hTargetSide
  have hClasses : α = A₀.classes := by
    funext i
    rw [A₀.class_eq]
    apply (Classes.class_eq_iff l₀.group _ _).mpr
    refine ⟨1,Or.inl ?_⟩
    simp only [one_mul,inv_one,mul_one]
    rfl
  have hDesc : cutData l₀.group α (hα).1 (hα).2.1 (hα).2.2 hf₀ β₀ = (T) t :=
    original_native_cut_descriptor_tuple_congr l₀.group α A₀.classes (hα).1 A₀.injective
      (hα).2.1 A₀.simple (hα).2.2 A₀.disjoint hf₀ β₀ hClasses
  have hiso := iso.symm
  rw [← hDesc] at hiso
  obtain ⟨M',hMatch⟩ := exists_original_child_marking_adapted_to_inherited_axes W S₀ l₀ a₀ a ha₀ ha
    hiso _ M₀ b hPull
  obtain ⟨M',rfl⟩ := exists_equalSurface_original_marking hDeck M'
  exact ⟨M',b,d,hb,hbIn,hWord,hMatch⟩


/-- Reindex an already chosen chamber marking into the original target
order. Its based marked deck map remains the same after the index cast. -/
theorem exists_original_child_marking_target_reindex
    (A : (Q).Isomorphism D) (t : Fin D.components)
    (M : let c := A.vertexEquiv.symm t
      CoreMarking (S (A.vertexEquiv c)).reference (G₀ c)
        (reindexPeripheral (S (A.vertexEquiv c)).referencePeripheral
          ((originalPieceCuspWallOrder Q c).trans (A.boundaryIndexEquiv c))) (PC c) (PB c)) :
    let c := A.vertexEquiv.symm t
    let h := A.vertexEquiv.apply_symm_apply t
    ∃ N : CoreMarking (S t).reference (G₀ c)
        (reindexPeripheral (S t).referencePeripheral
          ((originalPieceCuspWallOrder Q c).trans ((A.symm.boundaryIndexEquiv t).symm))) (PC c) (PB c),
      ∀ d : Deck (S t).reference.val, N.equivalence d =
        M.equivalence (equalSurfaceDeck (congrArg (fun t => (S t).reference.val) h.symm) d) := by
  intro c h
  let idx := A.boundaryIndexEquiv c
  have hMove (v : Fin D.components) (hv : A.vertexEquiv c = v) :
      ∃ N : CoreMarking (S v).reference (G₀ c)
          (reindexPeripheral (S v).referencePeripheral
            ((originalPieceCuspWallOrder Q c).trans
              (idx.trans (finCongr (congrArg D.boundaryCount hv))))) (PC c) (PB c),
        ∀ d : Deck (S v).reference.val, N.equivalence d =
          M.equivalence (equalSurfaceDeck (congrArg (fun t => (S t).reference.val) hv.symm) d) := by
    subst v
    exact ⟨M,fun _ => rfl⟩
  have hIdx : (A.symm.boundaryIndexEquiv t).symm =
      idx.trans (finCongr (congrArg D.boundaryCount h)) := Equiv.ext (A.boundaryIndexEquiv_inverse_read t)
  rw [hIdx]
  exact hMove t h

end WP.V5.GenuineChildCut
