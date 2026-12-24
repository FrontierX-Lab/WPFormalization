import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDirectionLinear

/-! Realize two chart derivations on one square-zero family with two independent directions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

open PencilGrad Variation

local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n m : ℕ} {hr : 2 < 2 * g + n}
    {P Y S : Scheme.{0}} {F : StableMarkedCurveFamily K g n}
    (C : MarkedChartSpan (𝟙 K) (models hr m).ground F (models hr m).family P)
    {j : Y ⟶ F.prestable.curve} {p : Y ⟶ S} {r : S ⟶ K}
    (H : IsPullback j p F.prestable.projection r)

local notation "M" => models hr m
local notation "D" => ordered m g n
local notation "E" => universalParameter m g

open scoped DualNumber
open TrivSqZeroExt
variable {R : Type} [CommRing R] [Algebra ℂ R] {l : Spec (CommRingCat.of R) ⟶ P}
    (hl : l ≫ C.left = Spec.algebraMap ℂ R) (a : R →ₐ[ℂ] ℂ)


variable (hc : C.Universal) {q : Y ⟶ Spec (CommRingCat.of ℂ[ε])}
    (J : IsPullback j q F.prestable.projection (Spec.algebraMap ℂ ℂ[ε]))

variable {Z : Scheme.{0}} {k : Z ⟶ F.prestable.curve}
    {t : Z ⟶ Spec (CommRingCat.of Two)}
    (G : IsPullback k t F.prestable.projection (Spec.algebraMap ℂ Two))
    (d e : Der a)

def both : R →ₐ[ℂ] Two where
  toFun r := ⟨a r, d.val r, e.val r⟩
  map_zero' := TrivSqZeroExt.ext (map_zero a) (Prod.ext
    (by simpa using d.property.2.2 0) (by simpa using e.property.2.2 0))
  map_one' := TrivSqZeroExt.ext (map_one a) (Prod.ext
    (by simpa using d.property.2.2 1) (by simpa using e.property.2.2 1))
  map_add' x y := TrivSqZeroExt.ext (map_add a x y) (Prod.ext (d.property.1 x y) (e.property.1 x y))
  map_mul' x y := TrivSqZeroExt.ext (map_mul a x y)
    (Prod.ext (d.property.2.1 x y) (e.property.2.1 x y))
  commutes' r := TrivSqZeroExt.ext (a.commutes r) (Prod.ext (d.property.2.2 r) (e.property.2.2 r))

def mix (L : Direction) : Der a := by
  let v := (TrivSqZeroExt.map L).comp (both a d e)
  have hf (r : R) : (v r).fst = a r := fst_map _ _
  refine ⟨fun r => (v r).snd, fun x y => ?_, fun x y => ?_, fun r => ?_⟩
  · change (v (x + y)).snd = _
    rw [map_add]
    rfl
  · change (v (x * y)).snd = a x * (v y).snd + (v x).snd * a y
    rw [map_mul, DualNumber.snd_mul, hf, hf]
  · change (v (algebraMap ℂ R r)).snd = _
    rw [v.commutes]
    rfl

theorem mix_apply (L : Direction) (x : R) : (mix a d e L).val x = L (d.val x, e.val x) :=
  snd_map L (both a d e x)

theorem along_point (L : Direction) :
    specArrow (TrivSqZeroExt.map L) ≫ (point C hl (both a d e)).val =
      (point C hl (jetMap a (mix a d e L))).val := by
  have he : jetMap a (mix a d e L) = (TrivSqZeroExt.map L).comp (both a d e) :=
    AlgHom.ext fun r => TrivSqZeroExt.ext (fst_map L (both a d e r)).symm rfl
  change specArrow (TrivSqZeroExt.map L) ≫ specArrow (both a d e) ≫ l =
    specArrow (jetMap a (mix a d e L)) ≫ l
  rw [← Category.assoc, he, specArrow, specArrow, ← Spec.map_comp]
  rfl

theorem both_initial : specArrow first ≫ (point C hl (both a d e)).val = (point C hl a).val := by
  change specArrow first ≫ specArrow (both a d e) ≫ l = specArrow a ≫ l
  rw [← Category.assoc, specArrow, specArrow, ← Spec.map_comp]
  rfl

abbrev paired := read C G (point C hl (both a d e))

theorem paired_initial :
    Reduces (zeroSection G first) (initial C hl a).2 (paired C hl a G d e).2 :=
  read_comp C G _ (original F) (zero_left G first) (zero_down G first) _
    (both_initial C hl a d e)

theorem paired_along (L : Direction) :
    letI := separated_curve F
    Reduces (along J G L)
      (realize J (initial C hl a).2 (vary C hl a hc J (mix a d e L))).2
      (paired C hl a G d e).2 := by
  let _ := separated_curve F
  rw [vary_eq]
  exact read_comp C G _ J (along_base J G L) (along_down J G L) _
    (along_point C hl a d e L)

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
