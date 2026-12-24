import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverCategory

/-! The total category of unmarked stable families equipped with a section.
The section may meet the singular locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A point on the universal curve over a locally Noetherian test scheme. -/
structure StableCurveWithSection (U : Scheme.{0}) (g : ℕ) where
  family : StableMarkedFamilyOver U g 0
  point : family.base ⟶ family.family.prestable.curve
  section_eq : point ≫ family.family.prestable.projection = 𝟙 family.base

namespace StableCurveWithSection

variable {U : Scheme.{0}} {g : ℕ} {F G H : StableCurveWithSection U g}

private abbrev Arr (F G : StableCurveWithSection U g) :=
  {a : F.family ⟶ G.family // F.point ≫ a.totalMap = a.baseMap ≫ G.point}

private def ident (F : StableCurveWithSection U g) : Arr F F :=
  ⟨𝟙 _, (Category.comp_id F.point).trans (Category.id_comp F.point).symm⟩

private def paste (a : Arr F G) (b : Arr G H) : Arr F H :=
  ⟨a.val ≫ b.val, by
    change F.point ≫ a.val.totalMap ≫ b.val.totalMap =
      (a.val.baseMap ≫ b.val.baseMap) ≫ H.point
    rw [← Category.assoc, a.property, Category.assoc, b.property, Category.assoc]⟩

/-- Morphisms are Cartesian squares taking the given section to the other section. -/
@[instance_reducible]
def sectionCategory (U : Scheme.{0}) (g : ℕ) : Category (StableCurveWithSection U g) where
  Hom := Arr
  id := ident
  comp := paste
  id_comp a := Subtype.ext (Category.id_comp a.val)
  comp_id a := Subtype.ext (Category.comp_id a.val)
  assoc a b c := Subtype.ext (Category.assoc a.val b.val c.val)

attribute [instance] sectionCategory

/-- Keep the underlying unmarked family. -/
def forgetSection (U : Scheme.{0}) (g : ℕ) :
    StableCurveWithSection U g ⥤ StableMarkedFamilyOver U g 0 where
  obj X := X.family
  map a := a.val
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A factorization on the bases lifts uniquely, including when a section passes
through a node. The two projections of the target square force section compatibility. -/
theorem lift_unique (a : F ⟶ H) (b : G ⟶ H) (u : F.family.base ⟶ G.family.base)
    (hu : u ≫ b.val.baseMap = a.val.baseMap) :
    ∃! f : F ⟶ G, f.val.baseMap = u ∧ f ≫ b = a := by
  obtain ⟨v, ⟨hv, he⟩, huniq⟩ := StableMarkedFamilyOver.lift_unique a.val b.val u hu
  have hm : F.point ≫ v.totalMap = v.baseMap ≫ G.point := by
    apply b.val.square.hom_ext
    · have h : v.totalMap ≫ b.val.totalMap = a.val.totalMap :=
        congrArg StableMarkedFamilyOver.Arrow.totalMap he
      rw [Category.assoc, h, a.property, Category.assoc, b.property, ← Category.assoc, hv, hu]
    · rw [Category.assoc, v.square.w, ← Category.assoc, F.section_eq, Category.id_comp,
        Category.assoc, G.section_eq, Category.comp_id]
  refine ⟨⟨v, hm⟩, ⟨hv, Subtype.ext he⟩, ?_⟩
  rintro w ⟨h₁, h₂⟩
  exact Subtype.ext (huniq w.val ⟨h₁, congrArg Subtype.val h₂⟩)

end StableCurveWithSection

end WP.AlgebraicGeometry.MarkedCurves
