import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedComponentIndices


/-! Stability under attachment in arbitrary genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {g d m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open TopologicalSpace

variable {p : X ⟶ Spec (CommRingCat.of K)} {q : Y ⟶ Spec (CommRingCat.of K)}
    {r : Z ⟶ Spec (CommRingCat.of K)}
    {a : Fin (m + 1) → (Spec (CommRingCat.of K) ⟶ X)}
    {b : Fin (l + 1) → (Spec (CommRingCat.of K) ⟶ Y)}
    {c : Fin n → (Spec (CommRingCat.of K) ⟶ Z)}
    {i : X ⟶ Z} {j : Y ⟶ Z}

theorem equal_sides [IsClosedImmersion i] [IsClosedImmersion j] [IsReduced X]
    (h : PrestableFieldFibre p g) {a : k ⟶ X} {b : k ⟶ Y}
    (ha : a ≫ p = 𝟙 _) (hs : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (e f : Z ≅ Z) (he : indices (i ≫ e.hom) = indices (i ≫ f.hom)) :
    ∃ u : X ≅ X, u.hom ≫ i ≫ f.hom = i ≫ e.hom := by
  exact reducedClosedImmersion_exists_iso_of_range_eq _ _ (Set.Subset.antisymm
    (range_of_indices h ha (pullback_iso hs e) (cover_iso hc e) _ he.le)
    (range_of_indices h ha (pullback_iso hs f) (cover_iso hc f) _ he.symm.le))

theorem marked_restriction [IsClosedImmersion i] (hi : i ≫ r = p)
    (hc : ∀ t : Fin m, ∃ s, c s = a t.castSucc ≫ i)
    (e f : MarkedFamilyIso r r c c) (u : X ≅ X) (hu : u.hom ≫ i ≫ f.iso.hom = i ≫ e.iso.hom)
    (hl : a (Fin.last m) ≫ u.hom = a (Fin.last m)) :
    ∃ U : MarkedFamilyIso p p a a, U.iso.hom ≫ i ≫ f.iso.hom = i ≫ e.iso.hom := by
  have hp : u.hom ≫ p = p := by
    have hw := congrArg (· ≫ r) hu
    simpa only [Category.assoc, e.hom_over, f.hom_over, hi] using hw
  refine ⟨⟨u,hp,?_⟩,hu⟩
  intro t
  cases t using Fin.lastCases with
  | last => exact hl
  | cast t =>
    obtain ⟨s,hs⟩ := hc t
    apply (cancel_mono (i ≫ f.iso.hom)).mp
    rw [Category.assoc,hu, ← Category.assoc, ← Category.assoc, ← hs, e.marks, f.marks]

/-- Two automorphisms sending the same components to each side differ by
automorphisms of the original curves preserving even the attaching sections. -/
theorem restrict_pair [IsClosedImmersion i] [IsClosedImmersion j]
    [IsReduced X] [IsReduced Y] (hP : PrestableFieldFibre p g) (hQ : PrestableFieldFibre q d)
    (hi : i ≫ r = p) (hj : j ≫ r = q)
    (hs : IsPullback (a (Fin.last m)) (b (Fin.last l)) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (ha : ∀ t, a t ≫ p = 𝟙 _) (hb : ∀ t, b t ≫ q = 𝟙 _)
    (h₁ : ∀ t : Fin m, ∃ s, c s = a t.castSucc ≫ i)
    (h₂ : ∀ t : Fin l, ∃ s, c s = b t.castSucc ≫ j) (e f : MarkedFamilyIso r r c c)
    (h₃ : indices (i ≫ e.iso.hom) = indices (i ≫ f.iso.hom))
    (h₄ : indices (j ≫ e.iso.hom) = indices (j ≫ f.iso.hom)) :
    ∃ (U : MarkedFamilyIso p p a a) (V : MarkedFamilyIso q q b b),
      U.iso.hom ≫ i ≫ f.iso.hom = i ≫ e.iso.hom ∧ V.iso.hom ≫ j ≫ f.iso.hom = j ≫ e.iso.hom := by
  obtain ⟨u,hu⟩ := equal_sides hP (ha _) hs hc e.iso f.iso h₃
  obtain ⟨v,hv⟩ := equal_sides hQ (hb _) hs.flip (by rw [Set.union_comm,hc]) e.iso f.iso h₄
  have hw : (a (Fin.last m) ≫ u.hom) ≫ i ≫ f.iso.hom =
      (b (Fin.last l) ≫ v.hom) ≫ j ≫ f.iso.hom := by
    rw [Category.assoc, Category.assoc, hu, hv, ← Category.assoc, hs.w, Category.assoc]
  obtain ⟨w,h₅,h₆⟩ := (pullback_iso hs f.iso).exists_lift _ _ hw
  have hg : u.hom ≫ p = p := by
    simpa only [Category.assoc,e.hom_over,f.hom_over,hi] using congrArg (· ≫ r) hu
  have hw' : w = 𝟙 _ := by
    simpa only [Category.assoc,hg,ha,Category.comp_id] using congrArg (· ≫ p) h₅
  rw [hw', Category.id_comp] at h₅ h₆
  obtain ⟨U,hU⟩ := marked_restriction hi h₁ e f u hu h₅.symm
  obtain ⟨V,hV⟩ := marked_restriction hj h₂ e f v hv h₆.symm
  exact ⟨U,V,hU,hV⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
