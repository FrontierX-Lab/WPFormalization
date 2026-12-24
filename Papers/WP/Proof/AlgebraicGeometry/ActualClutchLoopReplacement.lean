import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopCover

/-! Replace one open chart and keep both resulting Cartesian squares. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {A B X Y Z P T I : Scheme.{0}}

variable {C D : Scheme.{0}}

theorem cartesian {u : A ⟶ X} {v : B ⟶ X} [IsOpenImmersion u]
    {j : C ⟶ Y} {w : D ⟶ Y} [IsOpenImmersion j]
    {a : A ⟶ C} {b : B ⟶ D} {m : X ⟶ Y} (hc : Set.range u ∪ Set.range v = Set.univ)
    (ha : u ≫ m = a ≫ j) (hb : v ≫ m = b ≫ w)
    (hov : b ⁻¹ᵁ (w ⁻¹ᵁ j.opensRange) ≤ v ⁻¹ᵁ u.opensRange) :
    IsPullback u a m j := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ ha
  ext x
  constructor
  · intro hx
    rcases hc.symm.le (Set.mem_univ x) with h | ⟨y,rfl⟩
    · exact h
    apply hov (show y ∈ _ from ?_)
    rw [← Scheme.Hom.comp_preimage,← hb]
    exact hx
  rintro ⟨y,rfl⟩
  change y ∈ (u ≫ m) ⁻¹ᵁ j.opensRange
  rw [ha]
  exact ⟨a y,rfl⟩

theorem replace_chart {u : A ⟶ X} {v : T ⟶ X} [IsOpenImmersion u] [IsOpenImmersion v]
    {l : I ⟶ A} {r : I ⟶ T} [IsOpenImmersion l] [IsOpenImmersion r]
    (H : IsPullback l r u v) (hc : Set.range u ∪ Set.range v = Set.univ)
    (p : A ⟶ B) [IsOpenImmersion (l ≫ p)]
    (hp : p ⁻¹ᵁ (l ≫ p).opensRange = l.opensRange)
    (q : X ⟶ Z) (b : B ⟶ Z) (hq : u ≫ q = p ≫ b) :
    ∃ (Y : Scheme.{0}) (d : Y ⟶ Z) (m : X ⟶ Y) (j : B ⟶ Y) (w : T ⟶ Y),
      IsOpenImmersion j ∧ IsOpenImmersion w ∧ Set.range j ∪ Set.range w = Set.univ ∧
      j ≫ d = b ∧ m ≫ d = q ∧ IsPullback u p m j ∧ IsPullback v (𝟙 _) m w := by
  let j := pushout.inl (l ≫ p) r
  let w := pushout.inr (l ≫ p) r
  have he : (l ≫ p) ≫ b = r ≫ v ≫ q := by
    rw [Category.assoc,← hq,← Category.assoc,H.w,Category.assoc]
  let d := pushout.desc b (v ≫ q) he
  have hj : j ≫ d = b := pushout.inl_desc _ _ _
  have hw : w ≫ d = v ≫ q := pushout.inr_desc _ _ _
  obtain ⟨m,hm,hm'⟩ := glue u v hc H (p ≫ j) w (by rw [← Category.assoc]; exact pushout.condition)
  have ht : v ≫ m = 𝟙 _ ≫ w := hm'.trans (Category.id_comp _).symm
  refine ⟨_,d,m,j,w,inferInstance,inferInstance,?_,hj,?_,?_,?_⟩
  · apply Set.eq_univ_of_forall
    intro y
    obtain ⟨a,x,hx⟩ := (pushoutTwoChartCover (l ≫ p) r).exists_eq y
    cases a
    · exact Or.inl ⟨x,hx⟩
    exact Or.inr ⟨x,hx⟩
  · apply ext u v hc
    · rw [← Category.assoc,hm,Category.assoc,hj,hq]
    rw [← Category.assoc,hm',hw]
  · apply cartesian hc hm ht
    rw [show w ⁻¹ᵁ j.opensRange = r.opensRange from pushoutRight_preimage_left _ _]
    rintro _ ⟨x,rfl⟩
    exact ⟨l x,congrArg (fun t => t x) H.w⟩
  apply cartesian ((Set.union_comm _ _).trans hc) ht hm
  rw [show j ⁻¹ᵁ w.opensRange = (l ≫ p).opensRange from pushoutLeft_preimage_right _ _,hp]
  rintro _ ⟨x,rfl⟩
  exact ⟨r x,congrArg (fun t => t x) H.w.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
