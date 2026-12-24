import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartExtension

/-! The small extension criterion can be checked after pulling back
to a family over the thickening itself. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry.Prestable
local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} {q : T ⟶ ground} {p : S ⟶ ground}
    {G H : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}

namespace MarkedChartSpan

variable (C : MarkedChartSpan q p G F W)

set_option maxHeartbeats 650000 in
-- Use a universal comparison after base change and both projection identities.
theorem lift_point (hc : C.Universal) [LocallyOfFinitePresentation p]
    (hr : 2 < 2 * g + n) {Z : Scheme.{0}} (s : Z ⟶ T) (i : V ⟶ Z)
    (h : ∀ B : MarkedChartSpan (s ≫ q) p (cartesianStableFamily G s) F V,
      B.left = i → B.Extends)
    (z : V ⟶ W) (hz : z ≫ C.left = i ≫ s) :
    ∃! t : Z ⟶ W, t ≫ C.left = s ∧ i ≫ t = z := by
  obtain ⟨P, ⟨e⟩, _⟩ := exists_actualStableChartPullback_finitePresentation
    (s ≫ q) p (cartesianStableFamily G s) F hr
  let E := represented e
  have he : E.Universal := represented_universal e
  obtain ⟨u, hu⟩ := C.universal_pullback_left s E hc he
  let a := hu.lift z i hz
  have ha : a ≫ E.left = i := hu.lift_snd _ _ _
  have hb : a ≫ u = z := hu.lift_fst _ _ _
  obtain ⟨t, ⟨ht, ht'⟩, htUnique⟩ := lift_section he a (h _ ha)
  rw [ha] at ht' htUnique
  refine ⟨t ≫ u, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, hu.w, ← Category.assoc, ht, Category.id_comp]
  · rw [← Category.assoc, ht', hb]
  rintro w ⟨hw, hw'⟩
  let b := hu.lift w (𝟙 Z) (hw.trans (Category.id_comp _).symm)
  have h₁ : b ≫ u = w := hu.lift_fst _ _ _
  have h₂ : b ≫ E.left = 𝟙 Z := hu.lift_snd _ _ _
  have heq : i ≫ b = a := by
    apply hu.hom_ext
    · rw [Category.assoc, h₁, hw', hb]
    · rw [Category.assoc, h₂, Category.comp_id, ha]
  rw [← h₁, htUnique b ⟨h₂, heq⟩]

end MarkedChartSpan
end WP.AlgebraicGeometry.MarkedCurves
