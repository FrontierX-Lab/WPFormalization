import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRefinedPantsRank
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeInheritedFineChamberCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipRealization
import Papers.WP.Proof.Geometry.ActualCompleteBorderedGeometry

/-! Read the full quantitatively bounded original pants cut inside a
pre-existing genuine coarse chamber, with the original geodesic periods. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut CompleteFiniteType
open WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Statements WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.CutTree WP.V5.Critical.DisjointPants.RefinedComponent
open WP.V5.ActualCutFibre WP.V5.Stage1.CoherentLift WP.V5.NativeCoordinates
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

/-- A maximal actual native simple cut has only pairs of pants, using
the genus of the same physical cofinite surface. -/
theorem actual_full_native_cut_trivalent (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] {n r : ℕ}
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hRank : r = pantsDimension (completeBorderedGeometry Δ hf).genus n) :
    let D := cutData Δ κ hi hs hd hf β
    ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3 := by
  intro D c
  let B := completeBorderedGeometry Δ hf
  have hC : B.cusps = n := (Nat.card_congr β).symm.trans (Nat.card_fin n)
  have hStable : WP.Stable B.genus n := by
    have h := completeBorderedGeometry_stability Δ hf
    change 2 < 2 * B.genus + B.cusps at h
    rwa [hC] at h
  have hLocal := native_marked_vertex_stable Δ κ hi hs hd hf β
  have hEuler : (∑ j, D.genus j) + r + 1 = B.genus + D.components :=
    cut_euler Δ κ hi hs hd hf β
  have hSum := pantsDimension_cut_add D hStable hLocal hEuler
  have hSum₀ : (∑ j : Fin D.components, pantsDimension (D.genus j) (D.boundaryCount j)) = 0 := by
    change r = pantsDimension B.genus n at hRank
    omega
  have hLe := Finset.single_le_sum
    (f := fun j => pantsDimension (D.genus j) (D.boundaryCount j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  rw [hSum₀] at hLe
  have h := hLocal c
  change WP.Stable (D.genus c) (D.boundaryCount c) at h
  unfold WP.Stable at h
  unfold pantsDimension at hLe
  omega

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n r k : ℕ} (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (β : Fin n ≃ ParabolicCuspClass l.group)
  (κ : Fin r → Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (ι : Fin k ↪ Fin r)

local notation "Δ" => l.group
local notation "η" => κ ∘ ι
local notation "gi" => hi.comp ι.injective
local notation "gs" => fun i : Fin k => hs (ι i)
local notation "gd" => fun i j h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "E" => orderedCut Δ η
local notation "Q" => cutData Δ η gi gs gd hf β
local notation "F" => cutData Δ κ hi hs hd hf β
local notation "G" => nativeOrderedCutGluing Δ κ hi hs hd hf β ι
local notation "α" => componentEquiv Δ η gi gs gd hf β
local notation "z" c:max => GlobalFactory.lift Δ E ((α).symm c)

include hs hd in
omit [DiscreteTopology l.group] in
private theorem exists_actual_internal_fine_cut_at
    (x : ℍ) {s : ℕ} (slot : Fin s ↪ Fin r)
    (hTrace : ∀ i, Classes.trace Δ (κ (slot i)) ⊆ ambientComponentImage Δ E x) :
    let X := cutSurface Γ.val l E x
    ∃ (b : Fin s → PSLAxis X) (d : Fin s → Δ), IsSimpleCut X b ∧
      (∀ i, range (b i).axis ⊆ cutComponent Δ E x) ∧
      (∀ i t, (b i).axis t = d i • (Classes.representative Δ (κ (slot i))).axis t) ∧
      (∀ i, (b i).period = Classes.length Δ (κ (slot i))) ∧
      ∀ i, ((b i).deck : PSL2) = (l.equivalence
        (d i * (deckEquiv Δ).symm (Classes.representative Δ (κ (slot i))).deck *
          (d i)⁻¹) : PSL2) := by
  intro X
  let Ω := pieceGroup Δ E x
  let m : SL2Lift (Deck X) :=
    withNativeGroup _ (cutLift Γ.val l E x) Ω (cutLift_group Γ.val l E x).symm
  let : IsCancelSMul m.group ℍ := pieceGroup_free Δ E x
  classical
  choose d v hv hLen hInside hWord using fun i =>
    exists_interior_cut_axis_of_ambient_trace Δ E x (κ (slot i)) (hTrace i)
  let b : Fin s → PSLAxis X := fun i => WP.V5.Local.CoreSL.axisToPSL X m (v i)
  have hProj (x : ℍ) :
      liftHomeomorph X m (WP.Geometry.HyperbolicModel.OrbitSurface.projection Ω x) =
        projection X x := rfl
  have hProjectEq (s t : ℍ) (he : projection X s = projection X t) :
      OrbitSurface.projection Δ s = OrbitSurface.projection Δ t := by
    have hEq : OrbitSurface.projection Ω s = OrbitSurface.projection Ω t := by
      apply (liftHomeomorph X m).injective
      simpa only [hProj] using he
    exact (ambientMap_project Δ E x s).symm.trans
      ((congrArg (ambientMap Δ E x) hEq).trans (ambientMap_project Δ E x t))
  refine ⟨b,d,⟨?_,?_⟩,hInside,hv,hLen,?_⟩
  · intro i t ht u hu he
    change t ∈ Ico 0 (v i).period at ht
    change u ∈ Ico 0 (v i).period at hu
    rw [hLen i] at ht hu
    have he' := hProjectEq ((v i).axis t) ((v i).axis u) he
    simp only [hv,OrbitSurface.projection_smul] at he'
    exact hs (slot i) ht hu he'
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩ ⟨_,⟨u,rfl⟩,he⟩
    have hEq := hProjectEq ((v j).axis u) ((v i).axis t) he
    simp only [hv,OrbitSurface.projection_smul] at hEq
    have hMem (k : Fin s) (t : ℝ) :
        OrbitSurface.projection Δ ((Classes.representative Δ (κ (slot k))).axis t) ∈
          Classes.trace Δ (κ (slot k)) :=
      mem_image_of_mem _ (mem_range_self t)
    exact Set.disjoint_left.mp (hd (slot i) (slot j) (slot.injective.ne hij))
      (hMem i t) (hEq ▸ hMem j u)
  · intro i
    change (m.equivalence ((deckEquiv Ω).symm (v i).deck) : PSL2) =
      (l.equivalence (d i * (deckEquiv Δ).symm (Classes.representative Δ (κ (slot i))).deck *
        (d i)⁻¹) : PSL2)
    rw [←m.projects,←l.projects,hWord i]


/-- A true finer pants cut contributes a full cut of the inherited
chamber, with every physical period bounded by its original ambient bound. -/
theorem exists_original_bounded_chamber_pants_cut
    (hFine : ∀ w, (F).genus w = 0 ∧ (F).boundaryCount w = 3)
    (L : ℝ) (hBound : ∀ i, Classes.length Δ (κ i) ≤ L)
    (c : Fin (Q).components) (hst : WP.Stable ((Q).genus c) ((Q).boundaryCount c))
    (x : ℍ) (hx : x ∈ cutOpen Δ E) (hxC : α (factoryVertex Δ E x hx) = c) :
    let s := pantsDimension ((Q).genus c) ((Q).boundaryCount c)
    let X := cutSurface Γ.val l E x
    ∃ b : Fin s → PSLAxis X, IsSimpleCut X b ∧
      (∀ i, range (b i).axis ⊆ cutComponent Δ E x) ∧ ∀ i, (b i).period ≤ L := by
  intro s X
  have hRank : Fintype.card (Edge G c) = s := actual_refined_pants_cuff_count G c hst hFine
  let τ := (Fintype.equivFinOfCardEq hRank).symm
  let slot : Fin s ↪ Fin r := ⟨fun i => (τ i).val,Subtype.val_injective.comp τ.injective⟩
  have hTrace (i : Fin s) : Classes.trace Δ (κ (slot i)) ⊆ ambientComponentImage Δ E x := by
    have ht := original_removed_fine_trace_subset_labelled_coarse_chamber Δ κ hi hs hd hf β ι
      (slot i) (τ i).property.1 0
    change Classes.trace Δ (κ (slot i)) ⊆
      ambientComponentImage Δ E (z ((G).vertexMap ((F).edgeVertex (slot i,0)))) at ht
    have he : (G).vertexMap ((F).edgeVertex (slot i,0)) = c := (τ i).property.2
    rw [he] at ht
    have hxV : factoryVertex Δ E x hx = (α).symm c :=
      ((α).eq_symm_apply).mpr hxC
    rw [factory_image_eq Δ E x hx,hxV]
    rw [factory_image_eq Δ E (z c) (GlobalFactory.lift_mem Δ E ((α).symm c))] at ht
    have hzV : factoryVertex Δ E (z c)
        (GlobalFactory.lift_mem Δ E ((α).symm c)) = (α).symm c := by
      unfold factoryVertex
      have hPoint : (⟨OrbitSurface.projection Δ (z c),GlobalFactory.lift_mem Δ E ((α).symm c)⟩ :
          GlobalFactory.complement Δ E) =
          GlobalFactory.representative Δ E ((α).symm c) :=
        Subtype.ext (GlobalFactory.lift_project Δ E ((α).symm c))
      rw [hPoint,GlobalFactory.representative_spec]
    rwa [hzV] at ht
  obtain ⟨b,_,hSimple,hInside,_,hLen,_⟩ :=
    exists_actual_internal_fine_cut_at Γ l κ hs hd ι x slot hTrace
  exact ⟨b,hSimple,hInside,fun i => (hLen i).trans_le (hBound (slot i))⟩

/-- Reading a refinement through its literal coarse tuple keeps the
same chosen lift even when the ordered fine tuple was enumerated anew. -/
theorem exists_original_bounded_chamber_pants_cut_of_tuple_eq
    (δ : Fin k → Classes.Primitive Δ) (hδ : η = δ)
    (hδi : Function.Injective δ)
    (hδs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (δ i)).axis)
      (Ico 0 (Classes.length Δ (δ i))))
    (hδd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (δ i)) (Classes.trace Δ (δ j)))
    (hFine : ∀ w, (F).genus w = 0 ∧ (F).boundaryCount w = 3)
    (L : ℝ) (hBound : ∀ i, Classes.length Δ (κ i) ≤ L)
    (x : ℍ) (hx : x ∈ cutOpen Δ (orderedCut Δ δ))
    (hStable : let C := cutData Δ δ hδi hδs hδd hf β
      let c := componentEquiv Δ δ hδi hδs hδd hf β
        (factoryVertex Δ (orderedCut Δ δ) x hx)
      WP.Stable (C.genus c) (C.boundaryCount c)) :
    let C := cutData Δ δ hδi hδs hδd hf β
    let c := componentEquiv Δ δ hδi hδs hδd hf β
      (factoryVertex Δ (orderedCut Δ δ) x hx)
    let s := pantsDimension (C.genus c) (C.boundaryCount c)
    let X := cutSurface Γ.val l (orderedCut Δ δ) x
    ∃ b : Fin s → PSLAxis X, IsSimpleCut X b ∧
      (∀ i, range (b i).axis ⊆ cutComponent Δ (orderedCut Δ δ) x) ∧ ∀ i, (b i).period ≤ L := by
  subst δ
  exact exists_original_bounded_chamber_pants_cut Γ l hf β κ hi hs hd ι hFine L hBound _
    hStable x hx rfl

end WP.V5.GenuineChildCut
