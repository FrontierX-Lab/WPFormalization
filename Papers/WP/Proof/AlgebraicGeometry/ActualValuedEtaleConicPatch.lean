import Papers.WP.Proof.AlgebraicGeometry.ActualValuedSectionTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedEtaleAxis

/-! Separating two marked sections that meet in the smooth locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
variable [Algebra ℂ R] {p : S ⟶ Spec (CommRingCat.of R)}
    {s : Spec (CommRingCat.of R) ⟶ S} (F : EtaleAxis p s) (d : R)

namespace EtaleAxis

open AxisChart
abbrev mapped := F.coord ≫ RelativeP1.polynomialChart ℂ R (parameter d) false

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


local notation "N" => BaseChange.polynomialChart ℂ R (parameter d) true
local notation "G" => BaseChange.structureMorphism ℂ R (parameter d)

variable [IsSeparated p] (D : Patch F.inc F.away.ι (F.projection d))

theorem down_outside : D.outside ≫ D.down = F.away.ι := D.outer.w.symm.trans (Category.id_comp _)

theorem down_inside : D.inside ≫ D.down = F.projection d ≫ F.inc := D.inner.w.symm

abbrev tail := pullback.fst (F.toConic d) (N) ≫ D.inside
abbrev tailCoord := pullback.snd (F.toConic d) (N)

theorem tail_base :
    F.tailCoord d ≫ axis R = F.tail d D ≫ D.down ≫ p := by
  have e₁ : N ≫ (G) = axis R := BaseChange.polynomialChart_ground _ _ _ _
  have e₂ : F.tailCoord d ≫ (N) = pullback.fst (F.toConic d) (N) ≫ F.toConic d :=
    pullback.condition.symm
  rw [← e₁, ← Category.assoc, e₂, Category.assoc, conic_base, tail, Category.assoc,
    ← Category.assoc D.inside, down_inside, Category.assoc]

/-- A section divisible in the original coordinate lifts into the affine tail
with the quotient as its new coordinate. -/
theorem divisible_lift (a : B ⟶ F.src) (x : R) (ha : a ≫ F.coord = value (d * x)) :
    ∃ y : B ⟶ pullback (F.toConic d) (N),
      (y ≫ F.tail d D) ≫ D.down = a ≫ F.inc ∧ y ≫ F.tailCoord d = value x := by
  have h : a ≫ F.mapped d = (value x ≫ (N)) ≫ contract d := by
    rw [projected, mapped, ← Category.assoc, ha]
  let v := pullback.lift a (value x ≫ (N)) h
  have hv : v ≫ F.toConic d = value x ≫ (N) := pullback.lift_snd _ _ _
  have hp : v ≫ F.projection d = a := pullback.lift_fst _ _ _
  let y := pullback.lift v (value x) hv
  have hy : y ≫ pullback.fst (F.toConic d) (N) = v := pullback.lift_fst _ _ _
  refine ⟨y, ?_, pullback.lift_snd _ _ _⟩
  rw [tail, ← Category.assoc y, hy, Category.assoc, down_inside, ← Category.assoc, hp]


omit [Algebra ℂ R] [IsSeparated p] in
theorem restrict (F : EtaleAxis p s) (i : T ⟶ S) [IsOpenImmersion i]
    {w : B ⟶ T} (hw : w ≫ i = s) : Nonempty (EtaleAxis (i ≫ p) w) := by
  let v := pullback.lift w F.lift (hw.trans F.fac.symm)
  let j := pullback.fst i F.inc
  let k := pullback.snd i F.inc
  have he : j ≫ i = k ≫ F.inc := pullback.condition
  apply recenter j (k ≫ F.coord) _ (show v ≫ j = w from pullback.lift_fst _ _ _) (r := 0)
  · rw [← Category.assoc, show v ≫ k = F.lift from pullback.lift_snd _ _ _, F.zero]
  rw [Category.assoc, F.base, ← Category.assoc, ← he, Category.assoc]

theorem apart_lift [IsLocalRing R] (t : B ⟶ S) (E : EtaleAxis p t)
    (h : t (IsLocalRing.closedPoint R) ≠ s (IsLocalRing.closedPoint R)) :
    ∃ w : B ⟶ D.src, w ≫ D.down = t ∧ Nonempty (EtaleAxis (D.down ≫ p) w) := by
  have hh : t (IsLocalRing.closedPoint R) ∈ Set.range F.away.ι := by
    rw [Scheme.Opens.range_ι]
    rintro ⟨z, hz⟩
    have hz' := congrArg p hz
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, F.section_eq, E.section_eq] at hz'
    exact h (hz.symm.trans (congrArg s hz'))
  obtain ⟨v, hv⟩ := lift_local F.away.ι t hh
  obtain ⟨C⟩ := E.restrict _ hv
  refine ⟨v ≫ D.outside, by rw [Category.assoc, down_outside, hv], ?_⟩
  refine ⟨⟨_, C.inc ≫ D.outside, C.coord, C.lift, inferInstance, inferInstance, ?_, ?_, C.cart⟩⟩
  · rw [C.base, Category.assoc, ← Category.assoc D.outside, down_outside]
  rw [← Category.assoc, C.fac]

end EtaleAxis

end WP.AlgebraicGeometry.MarkedCurves.SepTree
