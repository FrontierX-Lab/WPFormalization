import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedRectangleRestriction

/-! The product ideal of two transverse sections in a fibre product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

theorem avoid [IsClosedImmersion i] {z : Z} (h : z ∉ Set.range i) :
    ∃ (T : Scheme.{0}) (_ : IsAffine T) (u : T ⟶ Z) (_ : IsOpenImmersion u),
      z ∈ Set.range u ∧ i.ker.comap u = ⊤ := by
  obtain ⟨_, ⟨W,hW,rfl⟩,hz,hc⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (show z ∈ (Set.range i)ᶜ from h)
      i.isClosedEmbedding.isClosed_range.isOpen_compl
  refine ⟨_, inferInstance, hW.fromSpec, inferInstance, by rw [hW.range_fromSpec]; exact hz,
    (support_eq_bot_iff _).mp ?_⟩
  rw [support_comap]
  ext x
  change hW.fromSpec x ∈ (i.ker.support : Set Z) ↔ False
  rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq]
  exact iff_false_intro (hc (show hW.fromSpec x ∈ (W : Set Z) by
    rw [← hW.range_fromSpec]; exact Set.mem_range_self _))

theorem neighbourhood {R : Type} [CommRing R] [IsLocalRing R]
    (w : Spec (CommRingCat.of R) ⟶ X) :
    ∃ (T : Scheme.{0}) (_ : IsAffine T) (u : T ⟶ X) (_ : IsOpenImmersion u)
      (d : Spec (CommRingCat.of R) ⟶ T), d ≫ u = w := by
  obtain ⟨_, ⟨W,hW,rfl⟩,hz,_⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (w (IsLocalRing.closedPoint R))) isOpen_univ
  have hr : Set.range w ⊆ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    rintro _ ⟨y,rfl⟩
    change y ∈ w ⁻¹ᵁ W
    rw [Scheme.preimage_eq_top_of_closedPoint_mem w hz]
    trivial
  exact ⟨_, inferInstance, hW.fromSpec, inferInstance, IsOpenImmersion.lift _ _ hr,
    IsOpenImmersion.lift_fac _ _ _⟩

theorem open_rectangle (h : IsPullback f g p q)
    {U V : Scheme.{0}} (u : U ⟶ X) (v : V ⟶ Y) [IsOpenImmersion u] [IsOpenImmersion v] :
    ∃ (w : pullback (u ≫ p) (v ≫ q) ⟶ Z) (_ : IsOpenImmersion w),
      pullback.fst _ _ ≫ u = w ≫ f ∧ pullback.snd _ _ ≫ v = w ≫ g ∧
      Set.range w = f ⁻¹' Set.range u ∩ g ⁻¹' Set.range v := by
  let t := pullback.map (u ≫ p) (v ≫ q) p q u v (𝟙 S) (Category.comp_id _) (Category.comp_id _)
  let e := h.isoPullback
  refine ⟨t ≫ e.inv, inferInstance, ?_, ?_, ?_⟩
  · rw [Category.assoc, h.isoPullback_inv_fst]
    exact (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, h.isoPullback_inv_snd]
    exact (pullback.lift_snd _ _ _).symm
  · ext z
    have hm : z ∈ Set.range (t ≫ e.inv) ↔ e.hom z ∈ Set.range t := by
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x, by rw [← Scheme.Hom.comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
      · rintro ⟨x,hx⟩
        exact ⟨x, by rw [Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply,
          Iso.hom_inv_id]; rfl⟩
    rw [hm, Scheme.Pullback.range_map]
    simp only [Set.mem_inter_iff, Set.mem_preimage, ← Scheme.Hom.comp_apply,
      h.isoPullback_hom_fst, h.isoPullback_hom_snd, e]

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
