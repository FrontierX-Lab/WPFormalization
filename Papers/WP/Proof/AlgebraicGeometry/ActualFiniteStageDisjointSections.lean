import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Pairwise disjoint marked sections descend along affine transition
limits, using the closed coincidence locus of the actual sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X : Scheme.{0}} (s : T ⟶ S) (f : X ⟶ S)

/-- The actual scalar extension of a section, keeping its two projections. -/
def actualScalarSection (a : S ⟶ X) (ha : a ≫ f = 𝟙 S) : T ⟶ pullback s f :=
  pullback.lift (𝟙 T) (s ≫ a) (by rw [Category.assoc, ha, Category.id_comp, Category.comp_id])

@[reassoc]
theorem actualScalarSection_fst (a : S ⟶ X) (ha : a ≫ f = 𝟙 S) :
    actualScalarSection s f a ha ≫ pullback.fst s f = 𝟙 T := pullback.lift_fst _ _ _

@[reassoc]
theorem actualScalarSection_snd (a : S ⟶ X) (ha : a ≫ f = 𝟙 S) :
    actualScalarSection s f a ha ≫ pullback.snd s f = s ≫ a := pullback.lift_snd _ _ _

/-- A section's actual scalar extension forms the literal Cartesian square. -/
theorem actualScalarSection_isPullback (a : S ⟶ X) (ha : a ≫ f = 𝟙 S) :
    IsPullback (actualScalarSection s f a ha) s (pullback.snd s f) a := by
  have H : IsPullback (actualScalarSection s f a ha ≫ pullback.fst s f) s s (a ≫ f) := by
    rw [actualScalarSection_fst, ha]
    exact IsPullback.id_horiz s
  exact H.of_right (actualScalarSection_snd s f a ha) (IsPullback.of_hasPullback s f)

/-- The equality of two base-changed marked points is exactly equality
of their points on the original model over the image base point. -/
theorem actualScalarSection_apply_eq_iff (a b : S ⟶ X) (ha : a ≫ f = 𝟙 S)
    (hb : b ≫ f = 𝟙 S) (x : T) :
    actualScalarSection s f a ha x = actualScalarSection s f b hb x ↔ a (s x) = b (s x) := by
  have h₁ (c : S ⟶ X) (hc : c ≫ f = 𝟙 S) (y : T) :
      pullback.fst s f (actualScalarSection s f c hc y) = y := by
    rw [← Scheme.Hom.comp_apply, actualScalarSection_fst]
    rfl
  have h₂ (c : S ⟶ X) (hc : c ≫ f = 𝟙 S) (y : T) :
      pullback.snd s f (actualScalarSection s f c hc y) = c (s y) := by
    rw [← Scheme.Hom.comp_apply, actualScalarSection_snd, Scheme.Hom.comp_apply]
  constructor
  · intro H
    rw [← h₂ a ha, ← h₂ b hb, H]
  · intro H
    obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback
      (actualScalarSection_isPullback s f b hb) (actualScalarSection s f a ha x) (s x)
      ((h₂ a ha x).trans H)
    have h : y = x := (h₁ b hb y).symm.trans
      ((congrArg (fun z ↦ pullback.fst s f z) hy).trans (h₁ a ha x))
    exact h ▸ hy.symm

variable {I J : Type} [Category.{0} I] [IsCofiltered I] [Finite J]

/-- If a finite collection of marked sections is pointwise disjoint
on the limit, it is disjoint on an actual common refinement. -/
theorem exists_actualFiniteStage_disjointSections
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] {i : I}
    (g : X ⟶ D.obj i) [IsSeparated g]
    (a : J → (D.obj i ⟶ X)) (ha : ∀ j, a j ≫ g = 𝟙 _)
    (hD : Pairwise fun j k ↦ ∀ x : c.pt,
      actualScalarSection (c.π.app i) g (a j) (ha j) x ≠
        actualScalarSection (c.π.app i) g (a k) (ha k) x) :
    ∃ (k : I) (u : k ⟶ i), Pairwise fun j l ↦ ∀ x : D.obj k,
      actualScalarSection (D.map u) g (a j) (ha j) x ≠
        actualScalarSection (D.map u) g (a l) (ha l) x := by
  let P := {p : J × J // p.1 ≠ p.2}
  let Z (p : P) : Set (D.obj i) := {x | a p.1.1 x = a p.1.2 x}
  have hZ (p : P) : IsClosed (Z p) := by
    have _ : IsClosedImmersion (a p.1.2 ≫ g) := by rw [ha]; infer_instance
    have _ : IsClosedImmersion (a p.1.2) := IsClosedImmersion.of_comp _ g
    have H : Z p = (a p.1.1) ⁻¹' Set.range (a p.1.2) := by
      ext x
      change a p.1.1 x = a p.1.2 x ↔ ∃ y, a p.1.2 y = a p.1.1 x
      refine ⟨fun h ↦ ⟨x, h.symm⟩, ?_⟩
      rintro ⟨y, hy⟩
      have h : y = x := by
        have hy' := congrArg (fun z ↦ g z) hy
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha, ha] at hy'
        exact hy'
      exact h ▸ hy.symm
    rw [H]
    exact ((a p.1.2).isClosedEmbedding.isClosed_range).preimage (a p.1.1).continuous
  let U : (D.obj i).Opens := ⟨(⋃ p, Z p)ᶜ, (isClosed_iUnion_of_finite hZ).isOpen_compl⟩
  have hU : c.π.app i ⁻¹ᵁ U = ⊤ := by
    apply Opens.ext
    apply Set.eq_univ_of_forall
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact hD j.2 x ((actualScalarSection_apply_eq_iff (c.π.app i) g
      (a j.1.1) (a j.1.2) (ha j.1.1) (ha j.1.2) x).mpr hj)
  obtain ⟨k, u, hu⟩ := exists_map_eq_top D c hc U hU
  refine ⟨k, u, fun j l hjl x hx ↦ ?_⟩
  have H : D.map u x ∈ U := by
    have H : x ∈ ((D.map u ⁻¹ᵁ U : (D.obj k).Opens) : Set (D.obj k)) := by rw [hu]; trivial
    exact H
  exact H (Set.mem_iUnion.mpr ⟨⟨(j,l), hjl⟩,
    (actualScalarSection_apply_eq_iff (D.map u) g (a j) (a l) (ha j) (ha l) x).mp hx⟩)

end WP.AlgebraicGeometry.MarkedCurves
