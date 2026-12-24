import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionSpecialization

/-! Reduction for one additional mark to a collision of sections on the chosen stable model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace OpenExpansion

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

open FreshMark
local notation "p" => F.prestable.projection
local notation "b" => base F
local notation "q" => pullback.snd p b


variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] proper noeth sep psep

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L]

local notation "A" => Spec (CommRingCat.of V)
local notation "k" => Spec (CommRingCat.of L)
local notation "η" => Spec.algebraMap V L
local notation "o" => IsLocalRing.closedPoint V

variable (G : StableMarkedCurveFamily (Spec (CommRingCat.of L)) g (n + 1))
    (hG : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (u : Spec (CommRingCat.of V) ⟶ S)
    (e : actualStableSelectedMarks Fin.castSuccEmb G hG ⟶
      cartesianStableFamily F (Spec.algebraMap V L ≫ u))

local notation "x" => G.prestable.marks (Fin.last n)
local notation "j" => pullback.fst p (η ≫ u)

def collision : Prop :=
  ∃ (E : StableMarkedCurveFamily A g n)
    (z : actualStableSelectedMarks Fin.castSuccEmb G hG ⟶ cartesianStableFamily E η)
    (a : A ⟶ E.prestable.curve) (i : Fin n),
    a ≫ E.prestable.projection = 𝟙 _ ∧
    η ≫ a = x ≫ z.iso.hom ≫ pullback.fst E.prestable.projection η ∧
    a o = E.prestable.marks i o

omit [IsLocallyNoetherian S] [S.IsSeparated] [IsFractionRing V L] in
theorem collision_of_chart (a : A ⟶ F.prestable.curve) (i : Fin n)
    (ha : η ≫ a = x ≫ e.iso.hom ≫ j) (hu : a ≫ p = u) (hi : a o = F.prestable.marks i (u o)) :
    collision (V := V) G hG := by
  let E := cartesianStableFamily F u
  let z := e ≫ ((cartesianStableFamilyComposition u η).app F).inv
  let y := pullback.lift a (𝟙 A) (hu.trans (Category.id_comp u).symm)
  have hy : y ≫ pullback.snd p u = 𝟙 _ := pullback.lift_snd _ _ _
  have hy' : y ≫ pullback.fst p u = a := pullback.lift_fst _ _ _
  refine ⟨E, z, y, i, hy, ?_, specializes F u y hy i o ?_⟩
  · let v := iteratedPullbackIso p u η
    let l := pullback.fst (pullback.snd p u) η
    have hv : v.inv ≫ l ≫ pullback.fst p u = j := by
      rw [← iteratedPullbackIso_fst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    change η ≫ y = x ≫ (e.iso.hom ≫ v.inv) ≫ l
    apply pullback.hom_ext
    · rw [Category.assoc, hy', ha, Category.assoc, Category.assoc, Category.assoc, hv]
    · rw [Category.assoc, hy, Category.comp_id]
      change η = (x ≫ z.iso.hom ≫ pullback.fst E.prestable.projection η) ≫
        E.prestable.projection
      rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc z.iso.hom,
        show z.iso.hom ≫ pullback.snd E.prestable.projection η =
          G.prestable.projection from z.hom_over, ← Category.assoc,
        G.prestable.section_eq, Category.id_comp]
  · rw [← Scheme.Hom.comp_apply, hy', hi]

variable [Algebra ℂ V] [IsAlgClosed L]

open StableReal
theorem reduction (hr : 2 < 2 * g + n) (h : Extension g n V L) :
    (∃ D : StableMarkedCurveFamily A g (n + 1), Nonempty (G ⟶ cartesianStableFamily D η)) ∨
    collision (V := V) G hG := by
  obtain ⟨i, s, _, ⟨r⟩⟩ := extension_chart hr h (actualStableSelectedMarks Fin.castSuccEmb G hG)
  rcases or_collision (families hr i).family G hG s r (families hr i).ground with
    H | ⟨a, j₀, ha, hu, hi⟩
  · exact Or.inl H
  exact Or.inr (collision_of_chart (families hr i).family G hG s r a j₀ ha hu hi)

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
