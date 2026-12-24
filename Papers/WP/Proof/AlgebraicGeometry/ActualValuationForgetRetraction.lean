import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetOne
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedStableFamilies

/-! Descent through an attached curve and its restriction to the residual side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {S X Y Z W A T : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S}
    {a w : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    [IsClosedImmersion i] [IsClosedImmersion j]

theorem constant_on_side (hi : i ≫ r = p) (h : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hd : Disjoint (Set.range w) (Set.range a)) (f : Z ⟶ T)
    (hf : Constant p w (i ≫ f)) : Constant r (w ≫ i) f := by
  intro z C hC hw he x hx
  have hh : C ⊆ Set.range i ∨ C ⊆ Set.range j :=
    isPreirreducible_iff_isClosed_union_isClosed.mp hC.2 _ _
      i.isClosedEmbedding.isClosed_range j.isClosedEmbedding.isClosed_range
      (hc.symm ▸ Set.subset_univ _)
  have hsub : C ⊆ Set.range i := by
    apply hh.resolve_right
    intro h'
    obtain ⟨v,hv⟩ := h' hw
    obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback h (w z) v hv.symm
    exact Set.disjoint_left.mp hd (Set.mem_range_self z) ⟨t,ht⟩
  obtain ⟨u,rfl⟩ := hsub hx
  have hI : IsIrreducible (i ⁻¹' C) := by
    refine ⟨⟨w z,hw⟩,isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
    intro U V hU hV hUV
    have hl (R : Set X) (hr : C ⊆ i '' R) : i ⁻¹' C ⊆ R := by
      intro t ht
      obtain ⟨s',hs',he'⟩ := hr ht
      exact i.isClosedEmbedding.injective he' ▸ hs'
    apply Or.imp (hl U) (hl V)
    apply isPreirreducible_iff_isClosed_union_isClosed.mp hC.2 _ _
      (i.isClosedEmbedding.isClosedMap _ hU) (i.isClosedEmbedding.isClosedMap _ hV)
    rw [← Set.image_union,← Set.image_preimage_eq_of_subset hsub]
    exact Set.image_mono hUV
  exact hf z _ hI hw (fun y hy => (congrArg (fun d => d y) hi.symm).trans (he _ hy)) u hx

theorem restricted_descent [IsReduced Z] {c : Z ⟶ W} {v : X ⟶ A} {l : A ⟶ W}
    (hi : i ≫ r = p) (hb : b ≫ q = 𝟙 _) (h : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hd : Disjoint (Set.range w) (Set.range a)) (hv : v ≫ l = i ≫ c)
    (hdesc : Descends r (w ≫ i) c) : Descends p w v := by
  intro U f hf
  let H := pushout_of_cover h hc
  have e : a ≫ f = b ≫ q ≫ a ≫ f := by rw [← Category.assoc,hb,Category.id_comp]
  let m := H.desc f (q ≫ a ≫ f) e
  have hm : i ≫ m = f := H.inl_desc _ _ _
  obtain ⟨u,hu⟩ := hdesc m (constant_on_side hi h hc hd m (hm.symm ▸ hf))
  exact ⟨l ≫ u,by rw [← Category.assoc,hv,Category.assoc,hu,hm]⟩

theorem retraction [IsReduced Z] {c : Z ⟶ W} (hi : i ≫ r = p) (ha : a ≫ p = 𝟙 _)
    (h : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (hd : Disjoint (Set.range w) (Set.range a)) (hdesc : Descends r (w ≫ i) c) :
    ∃ f : W ⟶ Y, (j ≫ c) ≫ f = 𝟙 _ ∧ (i ≫ c) ≫ f = p ≫ b := by
  let H := pushout_of_cover h hc
  have e : a ≫ p ≫ b = b ≫ 𝟙 Y := by rw [← Category.assoc,ha,Category.id_comp,Category.comp_id]
  let u := H.desc (p ≫ b) (𝟙 _) e
  have hu : i ≫ u = p ≫ b := H.inl_desc _ _ _
  have hf : Constant p w (p ≫ b) := by
    intro z C _ hm he x hx
    exact congrArg b ((he x hx).trans (he _ hm).symm)
  obtain ⟨f,hf'⟩ := hdesc u (constant_on_side hi h hc hd u (hu.symm ▸ hf))
  refine ⟨f,?_,?_⟩
  · rw [Category.assoc,hf']
    exact H.inr_desc _ _ _
  rw [Category.assoc,hf',hu]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
