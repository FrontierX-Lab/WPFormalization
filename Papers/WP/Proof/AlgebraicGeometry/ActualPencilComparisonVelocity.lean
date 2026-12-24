import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonFibres

/-! The velocity equivalence for the actual dual-number points of a pencil comparison. -/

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

open TrivSqZeroExt
open scoped DualNumber

abbrev red := fstHom ℂ ℂ ℂ
abbrev Two := TrivSqZeroExt ℂ (ℂ × ℂ)
abbrev first := fstHom ℂ ℂ (ℂ × ℂ)

theorem onto (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℂᵐᵒᵖ V]
    [IsCentralScalar ℂ V] : Surjective (specArrow (fstHom ℂ ℂ V)) := by
  have mem (I : PrimeSpectrum (TrivSqZeroExt ℂ V)) (z : TrivSqZeroExt ℂ V) :
      z ∈ I.asIdeal ↔ z.fst = 0 := by
    constructor
    · intro h
      by_contra e
      have hu := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr e)
      exact I.isPrime.ne_top (I.asIdeal.eq_top_of_isUnit_mem h hu)
    · intro h
      have he : z * z = 0 := by
        apply TrivSqZeroExt.ext <;> simp [h]
      have hz : z * z ∈ I.asIdeal := he ▸ I.asIdeal.zero_mem
      exact (I.isPrime.mem_or_mem hz).elim id id
  constructor
  intro t
  refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
  apply PrimeSpectrum.ext
  exact Ideal.ext (fun z => (mem _ z).trans (mem _ z).symm)

variable (hc : C.Universal) {q : Y ⟶ Spec (CommRingCat.of ℂ[ε])}
    (J : IsPullback j q F.prestable.projection (Spec.algebraMap ℂ ℂ[ε]))
    (y : Points C (Spec.algebraMap ℂ ℂ))

theorem separated_curve (F : StableMarkedCurveFamily K g n) : F.prestable.curve.IsSeparated := by
  let _ := F.prestable.proper
  exact ⟨by rw [← terminal.comp_from F.prestable.projection]; infer_instance⟩

def velocity : pointed C y red ≃ space (read C (original F) y).2 := by
  let _ := separated_curve F
  let _ := zero_onto J red (onto ℂ)
  exact (fibre C J (original F) red y hc (onto ℂ) (zero_left J red) (zero_down J red)).trans
    (classification J _ (zero_left J red) (zero_down J red)).symm

theorem velocity_eq (z : pointed C y red) :
    letI := separated_curve F
    realize J (read C (original F) y).2 (velocity C hc J y z) = read C J z.val := by
  let _ := separated_curve F
  let _ := zero_onto J red (onto ℂ)
  exact congrArg Subtype.val ((classification J (read C (original F) y).2
    (zero_left J red) (zero_down J red)).apply_symm_apply
      (fibre C J (original F) red y hc (onto ℂ) (zero_left J red) (zero_down J red) z))

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
