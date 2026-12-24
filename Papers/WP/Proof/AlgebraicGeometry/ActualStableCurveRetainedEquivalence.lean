import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRetainedDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalGlobalLift

/-! Retaining the image section is fully faithful over arbitrary locally
Noetherian bases and realizes the universal curve over separated bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver S g n
private abbrev W (g : ℕ) := StableCurveWithSection S g

variable {g : ℕ} (h : 2 < 2 * g)

namespace StableMarkedFamilyOver

private abbrev T := retainPoint h
private abbrev Q := forgetPoint h

/-- Every Cartesian arrow of the contracted marked images lifts uniquely,
including when both sections meet nodes on nonreduced test schemes. -/
theorem retainPoint_map_bijective {F G : M g 1} :
    Function.Bijective (fun a : F ⟶ G => (retainPoint h).map a) :=
  retainPoint_bijective_of_separatedUniversal h (fun Y _ => universalPointFunctor_isEquivalence h Y)

/-- The original retained-section functor is fully faithful with no
restriction on the test bases beyond local Noetherianity. -/
def retainPoint_fullyFaithful : (retainPoint h).FullyFaithful where
  preimage {F G} a := (retainPoint_map_bijective h (F := F) (G := G) |>.2 a).choose
  map_preimage {F G} a :=
    (retainPoint_map_bijective h (F := F) (G := G) |>.2 a).choose_spec
  preimage_map {F G} a := (retainPoint_map_bijective h (F := F) (G := G)).1
    ((retainPoint_map_bijective h (F := F) (G := G) |>.2 ((retainPoint h).map a)).choose_spec)

end StableMarkedFamilyOver

namespace StableCurveWithSection

open StableMarkedFamilyOver

/-- Recovery on all Cartesian arrows between expanded sections is bijective. -/
theorem recoveredMap_bijective {X Y : W g} [X.family.base.IsSeparated]
    [Y.family.base.IsSeparated] : Function.Bijective (recoveredMap (X := X) (Y := Y) h) := by
  let _ : ((forgetPoint h).obj Y.expandSection).base.IsSeparated :=
    inferInstanceAs Y.family.base.IsSeparated
  exact recoveredMap_bijective_of_universal h (universalPointFunctor_isEquivalence h _)

end StableCurveWithSection

namespace StableMarkedFamilyOver

/-- Marked stable curves with separated ground scheme. -/
def separatedMarkedBase (g : ℕ) : ObjectProperty (M g 1) := fun F => F.base.IsSeparated

/-- Unmarked stable curves with an arbitrary section and separated ground scheme. -/
def separatedSectionBase (g : ℕ) : ObjectProperty (W g) := fun F => F.family.base.IsSeparated

/-- Keep the actual contracted image and its section. -/
def retainedSeparatedFunctor :
    (separatedMarkedBase g).FullSubcategory ⥤ (separatedSectionBase g).FullSubcategory :=
  (separatedSectionBase g).lift ((separatedMarkedBase g).ι ⋙ retainPoint h)
    (fun F => F.property)

/-- The inverse on objects is given by expansion of the actual section,
including sections passing through the singular locus. -/
theorem retainedSeparatedFunctor_isEquivalence :
    (retainedSeparatedFunctor h).IsEquivalence where
  faithful := by
    constructor
    intro F G a b he
    apply ObjectProperty.hom_ext
    apply (retainPoint_map_bijective h).injective
    exact congrArg (fun u : (retainedSeparatedFunctor h).obj F ⟶
      (retainedSeparatedFunctor h).obj G => u.hom) he
  full := by
    constructor
    intro F G a
    obtain ⟨b,hb⟩ := (retainPoint_map_bijective h (F := F.obj) (G := G.obj)).2 a.hom
    exact ⟨ObjectProperty.homMk b,ObjectProperty.hom_ext _ hb⟩
  essSurj := by
    constructor
    intro X
    let _ : X.obj.family.base.IsSeparated := X.property
    exact ⟨⟨X.obj.expandSection,X.property⟩,
      ⟨(separatedSectionBase g).isoMk (X.obj.recoverSection h)⟩⟩

/-- The total-category equivalence on all separated locally Noetherian tests. -/
def retainedSeparatedEquivalence :
    (separatedMarkedBase g).FullSubcategory ≌ (separatedSectionBase g).FullSubcategory :=
  letI := retainedSeparatedFunctor_isEquivalence h
  (retainedSeparatedFunctor h).asEquivalence

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
