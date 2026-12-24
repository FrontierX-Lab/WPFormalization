import Papers.WP.Proof.AlgebraicGeometry.ActualPencilOrderedProduct

/-! Retaining all ordered marks in the pullback square. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {S X Y : Scheme.{0}} {p : X ⟶ S} {n : ℕ}

namespace OrderedProduct

variable (D : OrderedProduct p n)

abbrev total := pullback p D.down

abbrev projection : D.total ⟶ D.base := pullback.snd p D.down

def mark (j : Fin n) : D.base ⟶ D.total :=
  pullback.lift (D.point j) (𝟙 D.base) (by rw [D.point_base, Category.id_comp])

theorem mark_section (j : Fin n) : D.mark j ≫ D.projection = 𝟙 _ := pullback.lift_snd _ _ _

theorem mark_point (j : Fin n) : D.mark j ≫ pullback.fst p D.down = D.point j :=
  pullback.lift_fst _ _ _

theorem mark_pullback {T : Scheme.{0}} (q : Y ⟶ T) (s : Fin n → (T ⟶ Y))
    (hs : ∀ i, s i ≫ q = 𝟙 T) (a : Y ⟶ X) (u : T ⟶ S) (ha : IsPullback a q p u) :
    ∃ (b : T ⟶ D.base) (v : Y ⟶ D.total),
      b ≫ D.down = u ∧ v ≫ pullback.fst p D.down = a ∧ IsPullback v q D.projection b ∧
      ∀ i, s i ≫ v = b ≫ D.mark i := by
  obtain ⟨b, ⟨hb,hx⟩, _⟩ := D.factors u (fun i => s i ≫ a)
    fun i => by rw [Category.assoc, ha.w, ← Category.assoc, hs, Category.id_comp]
  let v := pullback.lift a (q ≫ b) (by rw [Category.assoc, hb, ha.w])
  have hv : v ≫ pullback.fst p D.down = a := pullback.lift_fst _ _ _
  have hw : v ≫ D.projection = q ≫ b := pullback.lift_snd _ _ _
  refine ⟨b,v,hb,hv,?_,fun i => ?_⟩
  · apply IsPullback.of_right _ hw (IsPullback.of_hasPullback p D.down)
    rw [hv,hb]
    exact ha
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hv, mark_point, hx]
    · change (s i ≫ v) ≫ D.projection = (b ≫ D.mark i) ≫ D.projection
      rw [Category.assoc, Category.assoc, hw, mark_section, ← Category.assoc, hs,
        Category.id_comp, Category.comp_id]

end OrderedProduct

def ordered (m r n : ℕ) : OrderedProduct (family m r) n := by
  let _ := family_proper m r
  let _ := family_flat m r
  exact OrderedProduct.build (family m r) n

theorem exists_orderedFibre {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)
    (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (b : Spec (CommRingCat.of ℂ) ⟶ (ordered m r n).base)
      (v : F.prestable.curve ⟶ (ordered m r n).total),
      b ≫ (ordered m r n).down ≫ Spec.algebraMap ℂ (param m r) = 𝟙 _ ∧
      IsPullback v F.prestable.projection (ordered m r n).projection b ∧
      ∀ i, F.prestable.marks i ≫ v = b ≫ (ordered m r n).mark i := by
  obtain ⟨m,r,t,a,ha⟩ := exists_stableFibre F hr
  obtain ⟨b,v,hb,_,hv,hm⟩ := (ordered m r n).mark_pullback _ _ F.prestable.section_eq a _ ha
  refine ⟨m,r,b,v,?_,hv,hm⟩
  rw [← Category.assoc, hb, Spec.algebraMap, ← Spec.map_comp]
  have ht : t.toRingHom.comp (algebraMap ℂ (param m r)) = RingHom.id ℂ :=
    RingHom.ext fun x => (t.commutes x).trans rfl
  rw [← CommRingCat.ofHom_comp, ht, CommRingCat.ofHom_id, Spec.map_id]


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
