import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedCrossingCover

/-! The product ideal of two transverse sections in a fibre product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {R : Type} [CommRing R] [IsLocalRing R]

variable {X Y Z T U W : Scheme.{0}} {p : X ⟶ (Spec (CommRingCat.of R))}
    {q : Y ⟶ (Spec (CommRingCat.of R))} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : (Spec (CommRingCat.of R)) ⟶ X} {b : (Spec (CommRingCat.of R)) ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

/-- The two coordinate copies in the product over a local scheme meet transversely. -/
theorem crossing [IsClosedImmersion i] [IsClosedImmersion j]
    (h : IsPullback f g p q) (ha : a ≫ p = 𝟙 (Spec (CommRingCat.of R)))
    (hb : b ≫ q = 𝟙 (Spec (CommRingCat.of R)))
    (hi : i ≫ f = 𝟙 X) (hi' : i ≫ g = p ≫ b)
    (hj : j ≫ g = 𝟙 Y) (hj' : j ≫ f = q ≫ a) :
    i.ker ⊓ j.ker = i.ker * j.ker := by
  apply ext_open
  intro z
  by_cases hx : z ∈ Set.range i
  · by_cases hy : z ∈ Set.range j
    · obtain ⟨U,hU,u,hu,a',ea⟩ := neighbourhood a
      obtain ⟨V,hV,v,hv,b',eb⟩ := neighbourhood b
      obtain ⟨w,hw,hf,hg,hr⟩ := open_rectangle h u v
      refine ⟨_, inferInstance, w, hw, ?_, rectangle u v a' b' ea eb h ha hb hi hi' hj hj'
        (.of_hasPullback _ _) w hf hg⟩
      rw [hr]
      constructor
      · obtain ⟨y,rfl⟩ := hy
        exact ⟨a' (q y), by rw [← Scheme.Hom.comp_apply, ea, ← Scheme.Hom.comp_apply,
          ← hj', Scheme.Hom.comp_apply]⟩
      · obtain ⟨x,rfl⟩ := hx
        exact ⟨b' (p x), by rw [← Scheme.Hom.comp_apply, eb, ← Scheme.Hom.comp_apply,
          ← hi', Scheme.Hom.comp_apply]⟩
    · obtain ⟨T,hT,t,ht,hz,he⟩ := avoid hy
      refine ⟨T,hT,t,ht,hz,?_⟩
      rw [open_inf, open_mul, he, inf_top_eq]
      exact (mul_one _).symm
  · obtain ⟨T,hT,t,ht,hz,he⟩ := avoid hx
    refine ⟨T,hT,t,ht,hz,?_⟩
    rw [open_inf, open_mul, he, top_inf_eq]
    exact (one_mul _).symm

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
