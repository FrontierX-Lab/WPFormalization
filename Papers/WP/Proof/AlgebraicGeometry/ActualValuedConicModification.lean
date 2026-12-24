import Papers.WP.Proof.AlgebraicGeometry.ActualValuedProperPatch

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

theorem patch_of_cartesian (i : U ⟶ S) (k : V ⟶ S) [IsOpenImmersion i]
    [IsOpenImmersion k] (j : U ⟶ Z) (q : Y ⟶ Z) (m : T ⟶ Z) [IsOpenImmersion m]
    (u : T ⟶ Y) (sq : IsPullback (𝟙 T) u m q)
    (he : i ⁻¹ᵁ k.opensRange = j ⁻¹ᵁ m.opensRange) :
    Nonempty (Patch i k (pullback.fst j q)) := by
  let a := pullback.fst i k
  have ha : Set.range (a ≫ j) ⊆ Set.range m := by
    rintro _ ⟨x, rfl⟩
    change a x ∈ j ⁻¹ᵁ m.opensRange
    rw [← he, ← Scheme.Hom.opensRange_pullbackFst]
    exact ⟨x, rfl⟩
  let b := IsOpenImmersion.lift m (a ≫ j) ha
  have hb : b ≫ m = a ≫ j := IsOpenImmersion.lift_fac _ _ _
  let l := pullback.lift a (b ≫ u) (by rw [Category.assoc, ← sq.w, Category.id_comp, hb])
  have h₁ : l ≫ pullback.fst j q = a := pullback.lift_fst _ _ _
  have h₂ : l ≫ pullback.snd j q = b ≫ u := pullback.lift_snd _ _ _
  apply Patch.make l
  apply IsPullback.flip
  apply IsPullback.of_right _ (h₁.trans (Category.id_comp _).symm)
    (IsPullback.of_hasPullback j q).flip
  rw [h₂, ← hb]
  exact (IsPullback.of_vert_isIso (show CommSq b (𝟙 _) (𝟙 _) b from ⟨by simp⟩)).paste_horiz
    sq.flip

variable [Algebra ℂ R] {p : S ⟶ Spec (CommRingCat.of R)}
    {s : Spec (CommRingCat.of R) ⟶ S} (F : AxisChart p s) (d : R)

namespace AxisChart

def parameter (d : R) : ℂ[X] →+* R := Polynomial.eval₂RingHom (algebraMap ℂ R) d

abbrev line (d : R) := RelativeP1.Line ℂ R (parameter d)
abbrev conic (d : R) := BaseChange.Fibre ℂ R (parameter d)

abbrev mapped := F.coord ≫ RelativeP1.polynomialChart ℂ R (parameter d) false
abbrev contract (d : R) := ConicContraction.morphism ℂ R (parameter d) false
abbrev projection := pullback.fst (F.mapped d) (contract d)
abbrev toConic := pullback.snd (F.mapped d) (contract d)

theorem make_patch [IsSeparated p] : Nonempty (Patch F.inc F.away.ι (F.projection d)) := by
  apply patch_of_cartesian _ _ _ _ _ _ (ConicContraction.square ℂ R (parameter d) false)
  rw [F.away_eq, mapped, Scheme.Hom.comp_preimage]
  exact congrArg (fun U => F.coord ⁻¹ᵁ U) (RelativeP1.primary_preimage_infinity ℂ R
    (parameter d)).symm

instance proper : IsProper (F.projection d) :=
  MorphismProperty.pullback_fst _ _ (ConicContraction.proper ℂ R (parameter d) false)

theorem conic_base :
    F.toConic d ≫ BaseChange.structureMorphism ℂ R (parameter d) =
      F.projection d ≫ F.inc ≫ p := by
  rw [← ConicContraction.over_base ℂ R (parameter d) false, ← Category.assoc,
    toConic, ← pullback.condition, Category.assoc]
  have he : F.mapped d ≫ RelativeP1.toBase ℂ R (parameter d) = F.coord ≫ axis R := by
    rw [mapped, Category.assoc, RelativeP1.polynomialChart_ground]
    rfl
  rw [he]
  exact congrArg (fun f => F.projection d ≫ f) F.base

end AxisChart

end WP.AlgebraicGeometry.MarkedCurves.SepTree
