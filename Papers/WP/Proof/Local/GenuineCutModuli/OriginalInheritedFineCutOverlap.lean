import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberRegion
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalInheritedSiblingCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualNestedFiniteComponent
import Papers.WP.Proof.Local.BorderedSource.SingletonCutShoreTransport

/-! The exact full parent fine cut and the inherited child cut remove
the same points inside that original child's physical coarse chamber. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.ActualCutFibre
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r k : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤) (ι : Fin k ↪ Fin r)

local notation "Γ" => R.val
local notation "B" => nativeReferencePSLAxis Γ l ∘ κ
local notation "A" => nativeReferencePSLAxis Γ l ∘ (κ ∘ ι)
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "Q" => cutData l.group (κ ∘ ι) gi gs gd hf β
local notation "U" c:max => originalNativeRegluingChamber R l P (κ ∘ ι) gi gs gd hf c
local notation "S" c:max => componentSurface Γ A (U c)
local notation "C" c:max => CutTree.componentRegion Γ A (U c)
local notation "F" => orderedCut l.group (κ ∘ ι)
local notation "z" c:max => GlobalFactory.lift l.group F ((componentEquiv l.group (κ ∘ ι) gi gs gd hf β).symm c)

private theorem native_reference_singleton_open (i : Fin r) :
    CutTree.cutOpen Γ (fun _ : Fin 1 => B i) = FiniteCut.cutOpen l.group {κ i} := by
  have h := prescribedNativeTuple_cutOpen Γ l (fun _ : Fin 1 => B i)
  have ht := prescribedNativeTuple_nativeReferencePSLAxis Γ l (fun _ : Fin 1 => κ i)
  change prescribedNativeTuple Γ l (fun _ : Fin 1 => B i) = _ at ht
  rw [ht] at h
  have hK : orderedCut l.group (fun _ : Fin 1 => κ i) = {κ i} := by
    ext a
    simp [orderedCut]
  rw [hK] at h
  exact h.symm

/-- Every inherited axis inside a true native coarse chamber lies in
the interior of that original complete child's convex core. -/
theorem original_native_regluing_chamber_interior_core (c : Fin (Q).components) :
    C c = interior (WP.V5.Local.CoreCover.coreDomain (Deck (S c))) := by
  let hz := lift_mem l.group F ((componentEquiv l.group (κ ∘ ι) gi gs gd hf β).symm c)
  rw [←original_native_regluing_chamber_surface R l P (κ ∘ ι) gi gs gd hf c,
    ←native_cofinite_pieceDomain_eq_core R l (κ ∘ ι) gs gd (z c) hz,
    pieceDomain_interior_eq_component l.group F (z c) hz,
    original_native_regluing_chamber_region R l P (κ ∘ ι) gi gs gd hf c]

/-- The inherited axes on the actual complete child, the literal
relative/ambient overlap, and their exact common lifted physical walls. -/
theorem exists_original_inherited_native_fine_overlap
    {T : Type*} (label : Fin (Q).components ≃ T)
    (q : T → ℕ) (slot : Fin r ≃ Fin k ⊕ (Σ c, Fin (q c)))
    (hKeep : ∀ i : Fin k, slot (ι i) = Sum.inl i)
    (hTrace : ∀ (c : T) (i : Fin (q c)),
      Classes.trace l.group (κ (slot.symm (Sum.inr ⟨c,i⟩))) ⊆ ambientComponentImage l.group F (z (label.symm c)))
    (c : Fin (Q).components) :
    let ρ : Fin (q (label c)) → Fin r := fun i => slot.symm (Sum.inr ⟨label c,i⟩)
    ∃ (b : Fin (q (label c)) → PSLAxis (S c)) (d : Fin (q (label c)) → l.group),
      IsSimpleCut (S c) b ∧
      (∀ i, range (b i).axis ⊆ C c) ∧
      (∀ i, (orderedLiftedWall (S c) b i 1).val = (orderedLiftedWall Γ B (ρ i) (l.equivalence (d i))).val) ∧
      (∀ i, ((b i).deck : PSL2) = (l.equivalence (d i *
        (deckEquiv l.group).symm (Classes.representative l.group (κ (ρ i))).deck * (d i)⁻¹) : PSL2)) ∧
      CutTree.cutOpen Γ B ⊆ CutTree.cutOpen Γ A ∧
      (∀ x ∈ C c, x ∈ CutTree.cutOpen Γ B ↔ x ∈ CutTree.cutOpen (S c) b) := by
  intro ρ
  let e : Fin (q (label c)) ↪ Fin r := ⟨ρ,fun x y hxy => by
    have h := Sum.inr.inj (slot.symm.injective hxy)
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  have hCoarse := original_native_regluing_chamber_region R l P (κ ∘ ι) gi gs gd hf c
  have hDeck := original_native_regluing_chamber_surface R l P (κ ∘ ι) gi gs gd hf c
  let data (G : SurfaceGroup) : Prop :=
    ∃ (b : Fin (q (label c)) → PSLAxis G) (d : Fin (q (label c)) → l.group), IsSimpleCut G b ∧
      (∀ i, range (b i).axis ⊆ cutComponent l.group F (z c)) ∧
      (∀ i t, (b i).axis t = d i • (Classes.representative l.group (κ (ρ i))).axis t) ∧
      (∀ i, (b i).period = Classes.length l.group (κ (ρ i))) ∧
      ∀ i, ((b i).deck : PSL2) = (l.equivalence
        (d i * (deckEquiv l.group).symm (Classes.representative l.group (κ (ρ i))).deck * (d i)⁻¹) : PSL2)
  have hData : data (cutSurface Γ l F (z c)) :=
    exists_original_inherited_fine_chamber_cut R l κ hs hd (κ ∘ ι) gi gs gd hf β c e
      (fun i => by
        change Classes.trace l.group (κ (slot.symm (Sum.inr ⟨label c,i⟩))) ⊆ ambientComponentImage l.group F (z c)
        simpa only [label.symm_apply_apply] using hTrace (label c) i)
  obtain ⟨b,d,hb,hIn,hAxis,_,hWord⟩ : data (S c) := hDeck ▸ hData
  have hInside (i : Fin (q (label c))) : range (b i).axis ⊆ C c := hCoarse.symm ▸ hIn i
  let p (i : Fin (q (label c))) := signedTranslatedPSLAxis (B (ρ i)) (l.equivalence (d i)) false
  have hMatch (i : Fin (q (label c))) : range (b i).axis = range (p i).axis := by
    rw [signedTranslatedPSLAxis_range,←Set.range_comp]
    congr 1
    funext t
    exact (hAxis i t).trans (lift_action Γ l (d i) ((B (ρ i)).axis t)).symm
  have hWall (i : Fin (q (label c))) : (orderedLiftedWall (S c) b i 1).val =
      (orderedLiftedWall Γ B (ρ i) (l.equivalence (d i))).val := by
    change (fun x : ℍ => ((1 : Deck (S c)) : PSL2) • x) '' range (b i).axis = _
    rw [show (fun x : ℍ => ((1 : Deck (S c)) : PSL2) • x) = id from
      funext (fun x => by simp),Set.image_id,hMatch i,signedTranslatedPSLAxis_range]
    rfl
  have hRelative (i : Fin (q (label c))) :
      CutTree.cutOpen Γ (fun _ : Fin 1 => B (ρ i)) = CutTree.cutOpen Γ (fun _ : Fin 1 => p i) := by
    have ht : pslAxisTrace Γ (B (ρ i)) = pslAxisTrace Γ (p i) := by
      symm
      apply pslAxisTrace_eq_of_conjugateOrInverse
      refine ⟨l.equivalence (d i),Or.inl ?_⟩
      rfl
    simp only [CutTree.cutOpen,downstairsCut,ht]
  refine ⟨b,d,hb,hInside,hWall,hWord,?_⟩
  apply original_nested_full_fine_cutOpen_iff Γ A (U c) b p B hMatch
    (fun i => (hMatch i).symm.trans_subset (hInside i))
    (fun i => ⟨ι i,rfl⟩) (fun i => ⟨ρ i,hRelative i⟩)
  intro j
  rcases h : slot j with i | ⟨c',i⟩
  · refine Or.inr ?_
    have hj : j = ι i := slot.injective (h.trans (hKeep i).symm)
    subst j
    intro x hx
    change projection Γ x ∉ ⋃ _ : Fin 1, pslAxisTrace Γ (B (ι i))
    intro hx'
    obtain ⟨_,hp⟩ := mem_iUnion.mp hx'
    exact hx.1 (mem_iUnion.mpr ⟨i,hp⟩)
  · have hj : j = slot.symm (Sum.inr ⟨c',i⟩) := slot.eq_symm_apply.mpr h
    subst j
    by_cases hc : c' = label c
    · subst c'
      exact Or.inl ⟨i,hRelative i⟩
    · right
      rw [native_reference_singleton_open R l κ,hCoarse]
      have hDifferent : c ≠ label.symm c' := fun h => hc (label.eq_symm_apply.mp h).symm
      exact original_sibling_fine_cut_avoids_coarse_chamber l.group (κ ∘ ι) gi gs gd hf β
        c (label.symm c') hDifferent _ (hTrace c' i)

end WP.V5.GenuineChildCut
