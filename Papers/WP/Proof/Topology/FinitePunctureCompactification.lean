import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic

/-! A homeomorphism of complements determines the finite added
punctures when every puncture has connected deleted neighborhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology

namespace WP.Topology

/-- Open neighborhoods with connected nonempty interiors after deleting
the puncture, small enough to avoid every other named puncture. -/
def ConnectedPunctureBasis {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ a ∈ A, ∀ U : Set X, U ∈ 𝓝 a →
    ∃ V : Set X, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ V ∩ A ⊆ {a} ∧ IsConnected (V \ A)

private theorem complement_dense_of_connectedPunctureBasis
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : ConnectedPunctureBasis A) :
    Dense Aᶜ := by
  intro x
  by_cases hx : x ∈ A
  · apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨V,_,_,hV,_,⟨⟨y,hy⟩,_⟩⟩ := hA x hx U hU
    exact ⟨y,hV hy.1,hy.2⟩
  · exact subset_closure hx

private theorem connected_puncture_transports_to_one_neighborhood
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space X] {A : Set X} {B : Set Y}
    (e : (Aᶜ : Set X) ≃ₜ (Bᶜ : Set Y)) (hA : ConnectedPunctureBasis A)
    (U : B → Set Y) (hOpen : ∀ b, IsOpen (U b)) (hEach : ∀ b, b.val ∈ U b)
    (hDis : Pairwise (Disjoint on U)) (a : A) :
    ∃ (b : B) (V : Set X), IsOpen V ∧ a.val ∈ V ∧
      ∀ x : (Aᶜ : Set X), x.val ∈ V → (e x).val ∈ U b := by
  let K : Set Y := (⋃ b, U b)ᶜ
  have hK : IsCompact K := (isOpen_iUnion hOpen).isClosed_compl.isCompact
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hNoCenter (y : K) : y.val ∉ B := fun hy => y.property (mem_iUnion.mpr ⟨⟨y.val,hy⟩,hEach _⟩)
  let J (y : K) : X := (e.symm ⟨y.val,hNoCenter y⟩).val
  have hJ : Continuous J := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk hNoCenter))
  have hRange : IsClosed (range J) := (isCompact_range hJ).isClosed
  have ha : a.val ∈ (range J)ᶜ := by
    rintro ⟨y,hy⟩
    have haJ : J y ∈ A := hy.symm ▸ a.property
    exact (e.symm ⟨y.val,hNoCenter y⟩).property haJ
  obtain ⟨V,hVOpen,hVa,hV,_hOne,hConn⟩ := hA a.val a.property (range J)ᶜ (hRange.isOpen_compl.mem_nhds ha)
  let V₀ : Set (Aᶜ : Set X) := Subtype.val ⁻¹' V
  have hV₀ : Subtype.val '' V₀ = V \ A := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨x,hy⟩,hx,rfl⟩
  let C : Set Y := (Subtype.val ∘ e) '' V₀
  have hC : IsPreconnected C := (IsInducing.subtypeVal.isPreconnected_image.mp (hV₀.symm ▸ hConn.2)).image _
    (continuous_subtype_val.comp e.continuous).continuousOn
  have hCover : C ⊆ ⋃ b, U b := by
    rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    let y : K := ⟨(e x).val,hn⟩
    have hEq : J y = x.val := congrArg Subtype.val (e.symm_apply_apply x)
    exact hV hx ⟨y,hEq⟩
  obtain ⟨p,hp⟩ := hConn.1
  let x : (Aᶜ : Set X) := ⟨p,hp.2⟩
  have hx : (e x).val ∈ C := ⟨x,hp.1,rfl⟩
  obtain ⟨b,hb⟩ := mem_iUnion.mp (hCover hx)
  let T : Set Y := ⋃ b' : {b' : B // b' ≠ b}, U b'.val
  have hT : IsOpen T := isOpen_iUnion (fun b' => hOpen b'.val)
  have hApart : Disjoint (U b) T := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨b',hb'⟩ := mem_iUnion.mp hz'
    exact disjoint_left.mp (hDis (Ne.symm b'.property)) hz hb'
  have hCC : C ⊆ U b ∪ T := by
    intro z hz
    obtain ⟨b',hb'⟩ := mem_iUnion.mp (hCover hz)
    by_cases he : b' = b
    · exact Or.inl (he ▸ hb')
    · exact Or.inr (mem_iUnion.mpr ⟨⟨b',he⟩,hb'⟩)
  have hOnly : C ⊆ U b := (hC.subset_or_subset (hOpen b) hT hApart hCC).resolve_right
    (fun he => disjoint_left.mp hApart hb (he hx))
  exact ⟨b,V,hVOpen,hVa,fun x hx => hOnly ⟨x,hx,rfl⟩⟩

private theorem extend_finite_puncture_map
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space X] [T2Space Y] {A : Set X} {B : Set Y}
    (hAf : A.Finite) (hBf : B.Finite) (hA : ConnectedPunctureBasis A)
    (e : (Aᶜ : Set X) ≃ₜ (Bᶜ : Set Y)) :
    ∃ E : X → Y, Continuous E ∧ (∀ x : (Aᶜ : Set X), E x.val = (e x).val) ∧ MapsTo E A B := by
  classical
  obtain ⟨U,hU,hUDis⟩ := hBf.t2_separation
  have hDis : Pairwise (Disjoint on (fun b : B => U b.val)) :=
    fun x y h => hUDis x.property y.property (fun he => h (Subtype.ext he))
  choose b V hVOpen hVa hV using (fun a : A => connected_puncture_transports_to_one_neighborhood
    e hA (fun b : B => U b.val) (fun b => (hU b.val).2) (fun b => (hU b.val).1) hDis a)
  let E (x : X) : Y := if hx : x ∈ A then (b ⟨x,hx⟩).val else (e ⟨x,hx⟩).val
  have hOld (x : (Aᶜ : Set X)) : E x.val = (e x).val := by
    simp only [E,dite_eq_right x.property]
  have hMark (a : A) : E a.val = (b a).val := by simp only [E,dite_eq_left a.property]
  refine ⟨E,continuous_iff_continuousAt.mpr (fun x => ?_),hOld,fun a ha => ?_⟩
  swap
  · rw [show E a = (b ⟨a,ha⟩).val from hMark ⟨a,ha⟩]
    exact (b ⟨a,ha⟩).property
  by_cases hx : x ∈ A
  · let a : A := ⟨x,hx⟩
    have ha : E x = (b a).val := hMark a
    change Tendsto E (𝓝 x) (𝓝 (E x))
    rw [tendsto_def]
    intro W hW
    obtain ⟨N,hNW,hOpen,hN⟩ := mem_nhds_iff.mp hW
    have hN' : (b a).val ∈ N := ha ▸ hN
    let U' (y : B) := if y = b a then U y.val ∩ N else U y.val
    have hOpen' (y : B) : IsOpen (U' y) := by
      by_cases hy : y = b a
      · simpa only [U',ite_eq_left hy] using (hU y.val).2.inter hOpen
      · simpa only [U',ite_eq_right hy] using (hU y.val).2
    have hEach' (y : B) : y.val ∈ U' y := by
      by_cases hy : y = b a
      · have he : y.val ∈ U y.val ∩ N := ⟨(hU y.val).1,hy.symm ▸ hN'⟩
        simpa only [U',ite_eq_left hy] using he
      · simpa only [U',ite_eq_right hy] using (hU y.val).1
    have hSub (y : B) : U' y ⊆ U y.val := by
      by_cases hy : y = b a
      · simpa only [U',ite_eq_left hy] using (inter_subset_left : U y.val ∩ N ⊆ U y.val)
      · simpa only [U',ite_eq_right hy] using (subset_rfl : U y.val ⊆ U y.val)
    have hDis' : Pairwise (Disjoint on U') := fun p q h => (hDis h).mono (hSub p) (hSub q)
    obtain ⟨c,V',hV',hxV',h'⟩ :=
      connected_puncture_transports_to_one_neighborhood e hA U' hOpen' hEach' hDis' a
    obtain ⟨Z,hZ,hxZ,hZSub,hZA,hConn⟩ := hA x hx (V a ∩ V')
      ((hVOpen a).inter hV' |>.mem_nhds ⟨hVa a,hxV'⟩)
    obtain ⟨y,hy⟩ := hConn.1
    let z : (Aᶜ : Set X) := ⟨y,hy.2⟩
    have hz : (e z).val ∈ U (b a).val ∩ U c.val :=
      ⟨hV a z (hZSub hy.1).1,hSub c (h' z (hZSub hy.1).2)⟩
    have hc : c = b a := by
      by_contra he
      exact disjoint_left.mp (hDis (Ne.symm he)) hz.1 hz.2
    refine Filter.mem_of_superset (hZ.mem_nhds hxZ) (fun y hyZ => hNW ?_)
    by_cases hy : y ∈ A
    · have he : y = x := hZA ⟨hyZ,hy⟩
      exact he.symm ▸ hN
    · rw [hOld ⟨y,hy⟩]
      have hY := h' ⟨y,hy⟩ (hZSub hyZ).2
      rw [hc] at hY
      have he : U' (b a) = U (b a).val ∩ N := by simp only [U',ite_eq_left rfl]
      exact (he ▸ hY).2
  · let a : (Aᶜ : Set X) := ⟨x,hx⟩
    apply (hAf.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.continuousAt_iff (x := a)).mp
    have hEq : E ∘ (Subtype.val : (Aᶜ : Set X) → X) = Subtype.val ∘ e := funext hOld
    rw [hEq]
    exact (continuous_subtype_val.comp e.continuous).continuousAt

/-- The complement homeomorphism has a unique extension between the
actual compact Hausdorff spaces, carrying exactly their deleted points. -/
theorem homeomorph_extending_finite_punctures
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    {A : Set X} {B : Set Y} (hAf : A.Finite) (hBf : B.Finite)
    (hA : ConnectedPunctureBasis A) (hB : ConnectedPunctureBasis B)
    (e : (Aᶜ : Set X) ≃ₜ (Bᶜ : Set Y)) :
    ∃ E : X ≃ₜ Y, (∀ x : (Aᶜ : Set X), E x.val = (e x).val) ∧ E '' A = B := by
  obtain ⟨F,hF,hOld,hAB⟩ := extend_finite_puncture_map hAf hBf hA e
  obtain ⟨G,hG,hBack,hBA⟩ := extend_finite_puncture_map hBf hAf hB e.symm
  have hGF : LeftInverse G F := by
    intro x
    apply closure_minimal (s := Aᶜ) (t := {x : X | G (F x) = x}) ?_
      (isClosed_eq (hG.comp hF) continuous_id) ((complement_dense_of_connectedPunctureBasis hA) x)
    intro z hz
    change G (F z) = z
    rw [show F z = (e ⟨z,hz⟩).val from hOld ⟨z,hz⟩, hBack]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨z,hz⟩)
  have hFG : RightInverse G F := by
    intro y
    apply closure_minimal (s := Bᶜ) (t := {y : Y | F (G y) = y}) ?_
      (isClosed_eq (hF.comp hG) continuous_id) ((complement_dense_of_connectedPunctureBasis hB) y)
    intro z hz
    change F (G z) = z
    rw [show G z = (e.symm ⟨z,hz⟩).val from hBack ⟨z,hz⟩, hOld]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  refine ⟨⟨⟨F,G,hGF,hFG⟩,hF,hG⟩,hOld,?_⟩
  exact subset_antisymm (image_subset_iff.mpr hAB) (fun y hy => ⟨G y,hBA hy,hFG y⟩)

#print axioms homeomorph_extending_finite_punctures

end WP.Topology
