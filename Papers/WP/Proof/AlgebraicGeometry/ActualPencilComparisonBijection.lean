import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonDerivations

/-! Bijection from comparison chart derivations to the explicit vector space of velocities. -/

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

abbrev initial := read C (original F) (point C hl a)
abbrev Solution := space (initial C hl a).2

def vary (d : Der a) : Solution C hl a :=
  velocity C hc J (point C hl a) (dualTest C hl a d)

theorem vary_eq (d : Der a) :
    letI := separated_curve F
    realize J (initial C hl a).2 (vary C hl a hc J d) =
      read C J (point C hl (jetMap a d)) :=
  velocity_eq C hc J (point C hl a) (dualTest C hl a d)

theorem vary_bijective [IsOpenImmersion l] : Function.Bijective (vary C hl a hc J) :=
  ((derivations C hl a).trans (velocity C hc J (point C hl a))).bijective

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
