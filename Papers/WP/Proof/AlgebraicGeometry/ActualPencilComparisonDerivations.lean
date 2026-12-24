import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonVelocity
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceTangent

/-! Chart derivations as pointed dual-number tests of a represented comparison. -/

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

abbrev Der (a : R →ₐ[ℂ] ℂ) := PencilSlice.tangent (algebraMap ℂ R) a.toRingHom

def point {A : Type} [CommRing A] [Algebra ℂ A] (v : R →ₐ[ℂ] A) :
    Points C (Spec.algebraMap ℂ A) :=
  ⟨specArrow v ≫ l, by rw [Category.assoc, hl, specArrow_over]⟩

def jetMap (d : Der a) : R →ₐ[ℂ] ℂ[ε] where
  toFun r := ⟨a r, d.val r⟩
  map_zero' := TrivSqZeroExt.ext (map_zero a) (by simpa using d.property.2.2 0)
  map_one' := TrivSqZeroExt.ext (map_one a) (by simpa using d.property.2.2 1)
  map_add' x y := TrivSqZeroExt.ext (map_add a x y) (d.property.1 x y)
  map_mul' x y := TrivSqZeroExt.ext (map_mul a x y) (d.property.2.1 x y)
  commutes' r := TrivSqZeroExt.ext (a.commutes r) (d.property.2.2 r)

def dualTest (d : Der a) : pointed C (point C hl a) red :=
  ⟨point C hl (jetMap a d), by
    change specArrow red ≫ specArrow (jetMap a d) ≫ l = specArrow a ≫ l
    rw [← Category.assoc, specArrow, specArrow, ← Spec.map_comp]
    rfl⟩

variable [IsOpenImmersion l]

theorem dualTest_injective : Function.Injective (dualTest C hl a) := by
  intro d e h
  have he : specArrow (jetMap a d) ≫ l = specArrow (jetMap a e) ≫ l :=
    congrArg (fun z => z.val.val) h
  have hh := Spec.map_injective ((cancel_mono l).mp he)
  apply Subtype.ext
  funext x
  have hh' : jetMap a d x = jetMap a e x := ConcreteCategory.congr_hom hh x
  exact congrArg TrivSqZeroExt.snd hh'

theorem dualTest_surjective : Function.Surjective (dualTest C hl a) := by
  rintro ⟨z, hz⟩
  change specArrow red ≫ z.val = specArrow a ≫ l at hz
  have he : Set.range z.val ⊆ Set.range l := by
    rintro _ ⟨x, rfl⟩
    let _ : Surjective (specArrow red) := onto ℂ
    obtain ⟨t, rfl⟩ := (specArrow red).surjective x
    exact ⟨specArrow a t, congrArg (fun f => f t) hz.symm⟩
  let f := IsOpenImmersion.lift l z.val he
  have hf : f ≫ l = z.val := IsOpenImmersion.lift_fac _ _ _
  have h₁ : specArrow red ≫ f = specArrow a :=
    (cancel_mono l).mp (by rw [Category.assoc, hf, hz])
  have h₂ : f ≫ Spec.algebraMap ℂ R = Spec.algebraMap ℂ ℂ[ε] := by
    rw [← hl, ← Category.assoc, hf, z.property]
  rw [← Spec.map_preimage f, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp] at h₂
  let v : R →ₐ[ℂ] ℂ[ε] := ⟨(Spec.preimage f).hom, fun r =>
    ConcreteCategory.congr_hom (Spec.map_injective h₂) r⟩
  have hv : specArrow v = f := Spec.map_preimage f
  rw [← hv, specArrow, specArrow, ← Spec.map_comp] at h₁
  have hv₀ (x : R) : (v x).fst = a x := ConcreteCategory.congr_hom (Spec.map_injective h₁) x
  have hδ : (fun x => (v x).snd) ∈ Der a := by
    refine ⟨fun x y => ?_, fun x y => ?_, fun r => ?_⟩
    · change (v (x + y)).snd = _
      rw [map_add]; rfl
    · change (v (x * y)).snd = a x * (v y).snd + (v x).snd * a y
      rw [map_mul, ← hv₀, ← hv₀]
      rfl
    · change (v (algebraMap ℂ R r)).snd = 0
      rw [v.commutes]; rfl
  let d : Der a := ⟨_, hδ⟩
  have hV : jetMap a d = v := AlgHom.ext fun x => TrivSqZeroExt.ext (hv₀ x).symm rfl
  refine ⟨d, Subtype.ext (Subtype.ext ?_)⟩
  change specArrow (jetMap a d) ≫ l = z.val
  rw [hV, hv, hf]

def derivations : Der a ≃ pointed C (point C hl a) red :=
  Equiv.ofBijective (dualTest C hl a) ⟨dualTest_injective C hl a, dualTest_surjective C hl a⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
