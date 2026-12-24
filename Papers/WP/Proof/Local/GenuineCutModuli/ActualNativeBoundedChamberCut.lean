import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedInheritedChamberCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedMulticurveRefinement

/-! The actual finer cut supplies the full bounded interior cut directly
in the original chamber's native matrix group. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut CompleteFiniteType
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.Statements WP.V5.Critical.DisjointPants.RefinedComponent
open WP.V5.ActualCutFibre WP.V5.Local.CutTree

section Inherited

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r k : ℕ} (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (ι : Fin k ↪ Fin r)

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

set_option maxHeartbeats 1150000 in
-- The original finite cut and its fine-slot dictionary bind each primitive to the same chamber.
/-- In the actual chamber of a coarser cut, each complementary fine cuff
has its original smooth simple native axis and its original period. -/
theorem exists_actual_bounded_native_chamber_pants_cut
    (hFine : ∀ w, (F).genus w = 0 ∧ (F).boundaryCount w = 3)
    (L : ℝ) (hBound : ∀ i, Classes.length Δ (κ i) ≤ L)
    (c : Fin (Q).components) (hst : WP.Stable ((Q).genus c) ((Q).boundaryCount c))
    (x : ℍ) (hx : x ∈ cutOpen Δ E) (hxC : α (factoryVertex Δ E x hx) = c) :
    let s := pantsDimension ((Q).genus c) ((Q).boundaryCount c)
    let Ω := pieceGroup Δ E x
    letI : IsCancelSMul Ω ℍ := pieceGroup_free Δ E x
    ∃ b : Fin s → PrimitiveAxis (DeckGroup Ω) univ,
      (∀ i, InjOn (OrbitSurface.projection Ω ∘ (b i).axis) (Ico 0 (b i).period)) ∧
      (∀ i j, i ≠ j → Disjoint (OrbitSurface.projection Ω '' range (b i).axis)
        (OrbitSurface.projection Ω '' range (b j).axis)) ∧
      (∀ i, range (b i).axis ⊆ cutComponent Δ E x) ∧ ∀ i, (b i).period ≤ L := by
  classical
  intro s Ω
  let : IsCancelSMul Ω ℍ := pieceGroup_free Δ E x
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
    have hxV : factoryVertex Δ E x hx = (α).symm c := ((α).eq_symm_apply).mpr hxC
    rw [factory_image_eq Δ E x hx,hxV]
    rw [factory_image_eq Δ E (z c) (GlobalFactory.lift_mem Δ E ((α).symm c))] at ht
    have hzV : factoryVertex Δ E (z c)
        (GlobalFactory.lift_mem Δ E ((α).symm c)) = (α).symm c := by
      unfold factoryVertex
      have hPoint : (⟨OrbitSurface.projection Δ (z c),GlobalFactory.lift_mem Δ E ((α).symm c)⟩ :
          GlobalFactory.complement Δ E) = GlobalFactory.representative Δ E ((α).symm c) :=
        Subtype.ext (GlobalFactory.lift_project Δ E ((α).symm c))
      rw [hPoint,GlobalFactory.representative_spec]
    rwa [hzV] at ht
  choose d v hv hLen hInside _ using fun i =>
    exists_interior_cut_axis_of_ambient_trace Δ E x (κ (slot i)) (hTrace i)
  have hAmbient (x₀ x₁ : ℍ) (he : OrbitSurface.projection Ω x₀ = OrbitSurface.projection Ω x₁) :
      OrbitSurface.projection Δ x₀ = OrbitSurface.projection Δ x₁ :=
    (ambientMap_project Δ E x x₀).symm.trans
      ((congrArg (ambientMap Δ E x) he).trans (ambientMap_project Δ E x x₁))
  refine ⟨v,?_,?_,hInside,fun i => (hLen i).trans_le (hBound (slot i))⟩
  · intro i t ht u hu he
    rw [hLen i] at ht hu
    have he' := hAmbient ((v i).axis t) ((v i).axis u) he
    simp only [hv,OrbitSurface.projection_smul] at he'
    exact hs (slot i) ht hu he'
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩ ⟨_,⟨u,rfl⟩,he⟩
    have hEq := hAmbient ((v j).axis u) ((v i).axis t) he
    simp only [hv,OrbitSurface.projection_smul] at hEq
    have hMem (k : Fin s) (t : ℝ) :
        OrbitSurface.projection Δ ((Classes.representative Δ (κ (slot k))).axis t) ∈
          Classes.trace Δ (κ (slot k)) :=
      mem_image_of_mem _ (mem_range_self t)
    exact Set.disjoint_left.mp (hd (slot i) (slot j) (slot.injective.ne hij))
      (hMem i t) (hEq ▸ hMem j u)

/-- Keep the caller's ordered coarse tuple and its actual fixed lift in
the native chamber extraction. -/
theorem exists_actual_bounded_native_chamber_pants_cut_of_tuple_eq
    (δ : Fin k → Classes.Primitive Δ) (hδ : η = δ) (hδi : Injective δ)
    (hδs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (δ i)).axis)
      (Ico 0 (Classes.length Δ (δ i))))
    (hδd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (δ i)) (Classes.trace Δ (δ j)))
    (hFine : ∀ w, (F).genus w = 0 ∧ (F).boundaryCount w = 3)
    (L : ℝ) (hBound : ∀ i, Classes.length Δ (κ i) ≤ L)
    (x : ℍ) (hx : x ∈ cutOpen Δ (orderedCut Δ δ))
    (hStable : let D := cutData Δ δ hδi hδs hδd hf β
      let v := componentEquiv Δ δ hδi hδs hδd hf β
        (factoryVertex Δ (orderedCut Δ δ) x hx)
      WP.Stable (D.genus v) (D.boundaryCount v)) :
    let D := cutData Δ δ hδi hδs hδd hf β
    let v := componentEquiv Δ δ hδi hδs hδd hf β
      (factoryVertex Δ (orderedCut Δ δ) x hx)
    let s := pantsDimension (D.genus v) (D.boundaryCount v)
    let Ω := pieceGroup Δ (orderedCut Δ δ) x
    letI : IsCancelSMul Ω ℍ := pieceGroup_free Δ (orderedCut Δ δ) x
    ∃ b : Fin s → PrimitiveAxis (DeckGroup Ω) univ,
      (∀ i, InjOn (OrbitSurface.projection Ω ∘ (b i).axis) (Ico 0 (b i).period)) ∧
      (∀ i j, i ≠ j → Disjoint (OrbitSurface.projection Ω '' range (b i).axis)
        (OrbitSurface.projection Ω '' range (b j).axis)) ∧
      (∀ i, range (b i).axis ⊆ cutComponent Δ (orderedCut Δ δ) x) ∧
      ∀ i, (b i).period ≤ L := by
  subst δ
  exact exists_actual_bounded_native_chamber_pants_cut Δ hf β κ hi hs hd ι
    hFine L hBound _ hStable x hx rfl

end Inherited

set_option maxHeartbeats 1350000 in
-- Refine the original labelled coarse cut and retain its literal chamber and bound.
/-- A nonempty coarse cut in a complete actual quotient has a full
native pants cut of its chosen piece with the ambient quantitative bound. -/
theorem exists_actual_bounded_native_pants_in_seed_chamber
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] {n k : ℕ}
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (δ : Fin k → Classes.Primitive Δ) (hδi : Injective δ)
    (hδs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (δ i)).axis)
      (Ico 0 (Classes.length Δ (δ i))))
    (hδd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (δ i)) (Classes.trace Δ (δ j)))
    (hk : 0 < k) (L : ℝ) (hLen : ∀ i, Classes.length Δ (δ i) ≤ L)
    (x : ℍ) (hx : x ∈ cutOpen Δ (orderedCut Δ δ)) :
    let K := orderedCut Δ δ
    let D := cutData Δ δ hδi hδs hδd hf β
    let v := componentEquiv Δ δ hδi hδs hδd hf β (factoryVertex Δ K x hx)
    let s := pantsDimension (D.genus v) (D.boundaryCount v)
    let r := pantsDimension (completeBorderedGeometry Δ hf).genus n
    let Ω := pieceGroup Δ K x
    letI : IsCancelSMul Ω ℍ := pieceGroup_free Δ K x
    ∃ b : Fin s → PrimitiveAxis (DeckGroup Ω) univ,
      (∀ i, InjOn (OrbitSurface.projection Ω ∘ (b i).axis) (Ico 0 (b i).period)) ∧
      (∀ i j, i ≠ j → Disjoint (OrbitSurface.projection Ω '' range (b i).axis)
        (OrbitSurface.projection Ω '' range (b j).axis)) ∧
      (∀ i, range (b i).axis ⊆ cutComponent Δ K x) ∧
      ∀ i, (b i).period ≤ (8 : ℝ)^r * ((OrbitSurface.area Δ univ).toReal + max 0 L) := by
  classical
  let K := orderedCut Δ δ
  let B := completeBorderedGeometry Δ hf
  let D := cutData Δ δ hδi hδs hδd hf β
  let j := componentEquiv Δ δ hδi hδs hδd hf β (factoryVertex Δ K x hx)
  let r := pantsDimension B.genus n
  have hBcusps : B.cusps = n := (Nat.card_congr β).symm.trans (Nat.card_fin n)
  have hStable : WP.Stable B.genus n := by
    have h := completeBorderedGeometry_stability Δ hf
    change 2 < 2 * B.genus + B.cusps at h
    rwa [hBcusps] at h
  have hLoc := native_marked_vertex_stable Δ δ hδi hδs hδd hf β
  have hEuler : (∑ j, D.genus j) + k + 1 = B.genus + D.components :=
    cut_euler Δ δ hδi hδs hδd hf β
  have hDim : K.card ≤ r := by
    have hRank := pantsDimension_cut_add D hStable hLoc hEuler
    have hCard : K.card = k := by
      change (Finset.univ.image δ).card = k
      rw [Finset.card_image_of_injective _ hδi,Finset.card_univ,Fintype.card_fin]
    dsimp only [r]
    rw [hCard]
    omega
  have hK : K.Nonempty := by
    let i : Fin k := ⟨0,hk⟩
    exact ⟨δ i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hL (d : Classes.Primitive Δ) (hd : d ∈ K) : Classes.length Δ d ≤ L := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hd
    exact hLen i
  obtain ⟨S,hKS,hS,hSimple,hDisj,hBound⟩ := exists_actual_bounded_pants_refinement Δ hf β K hK
    (orderedCut_simple Δ δ hδs) (orderedCut_disjoint Δ δ hδd) L hL hDim
  let e := S.equivFin.symm
  let θ : Fin S.card → Classes.Primitive Δ := fun i => (e i).val
  have hi : Injective θ := Subtype.val_injective.comp e.injective
  have hs (i) := hSimple (θ i) (e i).property
  have hd (i j) (h : i ≠ j) := hDisj (θ i) (e i).property (θ j) (e j).property (hi.ne h)
  let ι : Fin k ↪ Fin S.card :=
    ⟨fun i => e.symm ⟨δ i,hKS (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩,
      fun i j h => hδi (congrArg Subtype.val (e.symm.injective h))⟩
  have hEq : θ ∘ ι = δ := by
    funext i
    change (e (e.symm ⟨δ i,_⟩)).val = δ i
    rw [e.apply_symm_apply]
  have hFine := actual_full_native_cut_trivalent Δ hf β θ hi hs hd hS
  let N := (8 : ℝ)^r * ((OrbitSurface.area Δ univ).toReal + max 0 L)
  have hBound' (i : Fin S.card) : Classes.length Δ (θ i) ≤ N := hBound _ (e i).property
  exact exists_actual_bounded_native_chamber_pants_cut_of_tuple_eq Δ hf β θ hi hs hd ι
    δ hEq hδi hδs hδd hFine N hBound' x hx (hLoc j)

end WP.V5.GenuineChildCut
