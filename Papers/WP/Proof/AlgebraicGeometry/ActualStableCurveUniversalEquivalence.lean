import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalPoint

/-! Retaining the image point on a fixed unmarked family is an equivalence
on the full subcategory obtained from its expanded diagonal. A single
objectwise lifting condition suffices for the entire marked fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g : ℕ} (h : 2 < 2 * g) (Y : M g 0) [Y.base.IsSeparated]

private abbrev D := diagonalExpansion h Y
private abbrev T := universalPointFunctor h Y

attribute [local instance] diagonalSeparated

variable {X Z : markedOverCurve h Y}

/-- Compatibility with the given comparison to the fixed unmarked family
already forces uniqueness of the map to the expanded diagonal. -/
theorem diagonalExpansion_unique (a b : X ⟶ D h Y) : a = b := by
  have hb : a.left.baseMap = b.left.baseMap :=
    (diagonalExpansion_base h Y a).trans (diagonalExpansion_base h Y b).symm
  obtain ⟨_, _, hu⟩ := lift_unique X.hom (D h Y).hom a.left.baseMap
    (congrArg Arrow.baseMap (CostructuredArrow.w a))
  have he : (forgetPoint h).map a.left = (forgetPoint h).map b.left :=
    (hu _ ⟨rfl, CostructuredArrow.w a⟩).trans (hu _ ⟨hb.symm, CostructuredArrow.w b⟩).symm
  apply CostructuredArrow.hom_ext
  exact retainPoint_injective_into_expansion h (diagonalSection Y) (Subtype.ext he)

/-- Any two arrows to a pullback of the expanded diagonal agree as soon
as their base maps agree. -/
theorem universalPoint_arrow_unique (hZ : diagonalExpansionImage h Y Z)
    (a b : X ⟶ Z) (he : a.left.baseMap = b.left.baseMap) : a = b := by
  obtain ⟨k⟩ := hZ
  have eq : a.left ≫ k.left = b.left ≫ k.left :=
    congrArg (fun f : X ⟶ D h Y => f.left) (diagonalExpansion_unique h Y (a ≫ k) (b ≫ k))
  obtain ⟨_, _, hu⟩ := lift_unique (b.left ≫ k.left) k.left b.left.baseMap rfl
  exact CostructuredArrow.hom_ext _ _ ((hu _ ⟨he, eq⟩).trans (hu _ ⟨rfl, rfl⟩).symm)

/-- Every map of literal curve tests between two pullbacks of the expanded
diagonal lifts to an arrow of the one-marked families over the fixed family. -/
theorem universalPoint_arrow_exists (hX : diagonalExpansionImage h Y X)
    (hZ : diagonalExpansionImage h Y Z) (a : (T h Y).obj X ⟶ (T h Y).obj Z) :
    ∃ b : X ⟶ Z, (T h Y).map b = a := by
  obtain ⟨i⟩ := hX
  obtain ⟨j⟩ := hZ
  have he : a.hom.left ≫ j.left.baseMap = i.left.baseMap := by
    rw [diagonalExpansion_base h Y j, diagonalExpansion_base h Y i]
    exact Over.w a.hom
  obtain ⟨b, ⟨hb, hb'⟩, _⟩ := lift_unique i.left j.left a.hom.left he
  have hf : (forgetPoint h).map b ≫ Z.hom = X.hom := by
    rw [← CostructuredArrow.w j, ← Category.assoc, ← (forgetPoint h).map_comp,
      hb', CostructuredArrow.w i]
  exact ⟨CostructuredArrow.homMk b hf, ObjectProperty.hom_ext _
    (CostructuredArrow.hom_ext _ _ hb)⟩

/-- No choices of maps to the diagonal occur in the objects of this full
subcategory. The map on arrows is the original base map of the family. -/
def diagonalExpansionFunctor :
    (diagonalExpansionImage h Y).FullSubcategory ⥤ (universalPointTests Y).FullSubcategory :=
  (diagonalExpansionImage h Y).ι ⋙ universalPointFunctor h Y

/-- The actual marked subcategory of pullbacks realizes every point of the
fixed curve over all locally Noetherian bases, with all Cartesian arrows. -/
theorem diagonalExpansionFunctor_isEquivalence : (diagonalExpansionFunctor h Y).IsEquivalence where
  faithful := by
    constructor
    intro X Z a b he
    exact ObjectProperty.hom_ext _ (universalPoint_arrow_unique h Y Z.property a.hom b.hom
      (congrArg (fun f => f.hom.left) he))
  full := by
    constructor
    intro X Z a
    obtain ⟨b, hb⟩ := universalPoint_arrow_exists h Y X.property Z.property a
    exact ⟨ObjectProperty.homMk b, hb⟩
  essSurj := by
    constructor
    intro t
    obtain ⟨X, hX, e⟩ := exists_diagonalExpansion_lift h Y t
    exact ⟨⟨X, hX⟩, e⟩

/-- Equivalence with the category of tests of the genuine universal curve
via the original retained section. -/
def diagonalExpansionEquivalence :
    (diagonalExpansionImage h Y).FullSubcategory ≌ (universalPointTests Y).FullSubcategory :=
  letI := diagonalExpansionFunctor_isEquivalence h Y
  (diagonalExpansionFunctor h Y).asEquivalence

/-- The full universal-curve assertion is equivalent to existence, on
each object separately, of one Cartesian map to the expanded diagonal.
Neither uniqueness nor any naturality needs to be supplied. -/
theorem universalPointFunctor_isEquivalence_iff :
    (universalPointFunctor h Y).IsEquivalence ↔
      ∀ X : markedOverCurve h Y, Nonempty (X ⟶ diagonalExpansion h Y) := by
  constructor
  · intro he X
    have hw : retainedTest h Y X ≫ retainedTest h Y (D h Y) = retainedTest h Y X := by
      have e : retainedTest h Y (D h Y) = 𝟙 Y.family.prestable.curve := diagonalExpansion_test h Y
      rw [e]
      exact Category.comp_id _
    let k : (T h Y).obj X ⟶ (T h Y).obj (D h Y) :=
      ObjectProperty.homMk (Over.homMk (retainedTest h Y X) hw)
    exact ⟨(universalPointFunctor h Y).preimage k⟩
  · intro H
    exact {
      faithful := ⟨fun {X Z} {a b} he => universalPoint_arrow_unique h Y (H Z) a b
        (congrArg (fun f => f.hom.left) he)⟩
      full := ⟨fun {X Z} a => universalPoint_arrow_exists h Y (H X) (H Z) a⟩
      essSurj := universalPointFunctor_essSurj h Y }

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
