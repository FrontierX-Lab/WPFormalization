import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTwoDirections
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameLinearity

/-! The chart tangent bijection is linear, with the computed dimension. -/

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

open WP.AlgebraicGeometry.CurveGenus

private theorem linear_rank {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module ℂ A] [Module ℂ B] (f : A → B) (hf : Function.Bijective f)
    (h : ∀ d e c, f (d + c • e) = f d + (c : ℂ) • f e) :
    finrank ℂ A = finrank ℂ B := by
  have ha (x y) : f (x + y) = f x + f y := by simpa using h x y 1
  have hz : f 0 = 0 := by simpa using (ha 0 0).symm
  let l : A →ₗ[ℂ] B := ⟨⟨f, ha⟩, fun c e => by simpa [hz] using h 0 e c⟩
  exact (LinearEquiv.ofBijective l hf).finrank_eq

include hl hc J in
theorem comparison_rank [IsOpenImmersion l] : finrank ℂ (Der a) = count m g := by
  let O := (initial C hl a).1
  let _ : Algebra ℂ Γ(F.prestable.curve, O.U) :=
    (affineGroundConstants F.prestable.projection O.U).hom.toAlgebra
  let _ : Algebra ℂ Γ(F.prestable.curve, O.V) :=
    (affineGroundConstants F.prestable.projection O.V).hom.toAlgebra
  let _ := separated_curve F
  let G := IsPullback.of_hasPullback F.prestable.projection (Spec.algebraMap ℂ Two)
  let _ := zero_onto G first (onto (ℂ × ℂ))
  refine (linear_rank (vary C hl a hc J) (vary_bijective C hl a hc J) ?_).trans
    (space_rank (initial C hl a).2).2
  intro d e c
  let L := LinearMap.fst ℂ ℂ ℂ
  let N := LinearMap.snd ℂ ℂ ℂ
  have h₁ : mix a d e L = d := Subtype.ext (funext fun x => mix_apply a d e L x)
  have h₂ : mix a d e N = e := Subtype.ext (funext fun x => mix_apply a d e N x)
  have h₃ : mix a d e (L + c • N) = d + c • e :=
    Subtype.ext (funext fun x => mix_apply a d e (L + c • N) x)
  have h := linear_frame J G (initial C hl a).2 (paired C hl a G d e)
    (fun l => vary C hl a hc J (mix a d e l)) (zero_left G first)
    (paired_initial C hl a G d e) (paired_along C hl a hc J G d e) L N c
  rw [h₁, h₂, h₃] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
