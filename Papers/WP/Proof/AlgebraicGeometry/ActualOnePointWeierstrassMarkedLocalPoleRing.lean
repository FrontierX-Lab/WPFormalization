import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedPoleIdentities
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassSchemeDenseChart
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The genuine original marked local ring and its punctured chart over a local coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] [IsLocalRing R] (A B : R)

private abbrev S := chartRing R A B 1
private abbrev u := chartCoordinate R A B 1 0
private abbrev z := chartCoordinate R A B 1 2
private abbrev g := shortCubic_markedPoleFactor R A B

/-- The actual augmentation prime over the closed point of the base. -/
def shortCubic_markedClosedPrime : PrimeSpectrum (S R A B) :=
  PrimeSpectrum.comap (markChartEvaluation R A B) (IsLocalRing.closedPoint R)

abbrev ShortCubicMarkedLocalRing :=
  Localization.AtPrime (shortCubic_markedClosedPrime R A B).asIdeal

private abbrev M := ShortCubicMarkedLocalRing R A B
private abbrev j := algebraMap (S R A B) (M R A B)

/-- The local parameter is the original Y-chart coordinate X/Y. -/
abbrev shortCubic_markedLocalParameter : M R A B := j R A B (u R A B)

private abbrev t := shortCubic_markedLocalParameter R A B

/-- The true marked local ring evaluates back to the original local base. -/
def shortCubic_markedLocalEvaluation : M R A B →+* R :=
  IsLocalization.lift (S := M R A B) (M := (shortCubic_markedClosedPrime R A B).asIdeal.primeCompl)
    (g := markChartEvaluation R A B) (fun a => by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
      intro h
      exact a.property ((IsLocalRing.residue_eq_zero_iff _).mp h))

private abbrev ε := shortCubic_markedLocalEvaluation R A B

theorem shortCubic_markedLocalEvaluation_ground (a : S R A B) :
    ε R A B (j R A B a) = markChartEvaluation R A B a :=
  IsLocalization.lift_eq _ _

private theorem localFactor_unit : IsUnit (j R A B (g R A B)) := by
  apply IsLocalization.map_units (M R A B)
    (⟨g R A B, ?_⟩ : (shortCubic_markedClosedPrime R A B).asIdeal.primeCompl)
  change markChartEvaluation R A B (g R A B) ∉ IsLocalRing.maximalIdeal R
  rw [shortCubic_markedPoleFactor_evaluation]
  exact Ideal.one_notMem _

private theorem localFactor_eq :
    j R A B (z R A B) * j R A B (g R A B) = t R A B ^ 3 := by
  rw [← map_mul, shortCubic_markedPoleFactor_equation, map_pow]

/-- The actual marking cuts out the single original parameter in the true marked local ring. -/
theorem shortCubic_markedLocalEvaluation_kernel :
    RingHom.ker (ε R A B) = Ideal.span {t R A B} := by
  let I : Ideal (M R A B) := Ideal.span {t R A B}
  have ht : t R A B ∈ I := Ideal.mem_span_singleton_self _
  have hz : j R A B (z R A B) ∈ I := by
    apply (I.mul_unit_mem_iff_mem (localFactor_unit R A B)).mp
    rw [localFactor_eq]
    exact I.pow_mem_of_mem ht 3 (by decide)
  have hJ : RingHom.ker (markChartEvaluation R A B) ≤ I.comap (j R A B) := by
    rw [shortCubic_markedChart_kernel, Ideal.span_le, Set.pair_subset_iff]
    exact ⟨ht, hz⟩
  apply le_antisymm
  · intro a ha
    obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj
      (shortCubic_markedClosedPrime R A B).asIdeal.primeCompl a
    have hd : IsUnit (j R A B d.val) := IsLocalization.map_units (M R A B) d
    have hb : b ∈ RingHom.ker (markChartEvaluation R A B) := by
      have h := congrArg (ε R A B) hbd
      change ε R A B a = 0 at ha
      rw [map_mul, ha, zero_mul, shortCubic_markedLocalEvaluation_ground] at h
      exact h.symm
    apply (I.mul_unit_mem_iff_mem hd).mp
    rw [hbd]
    exact hJ hb
  · rw [Ideal.span_singleton_le_iff_mem]
    change ε R A B (j R A B (u R A B)) = 0
    rw [shortCubic_markedLocalEvaluation_ground, u, chartCoordinate, markChartEvaluation_fraction,
      markHomogeneousEvaluation_variable]
    rfl

theorem shortCubic_markedLocalParameter_evaluation : ε R A B (t R A B) = 0 := by
  change t R A B ∈ RingHom.ker (ε R A B)
  rw [shortCubic_markedLocalEvaluation_kernel]
  exact Ideal.mem_span_singleton_self _

private theorem parameter_regular : t R A B ∈ nonZeroDivisors (M R A B) := by
  have hz : j R A B (z R A B) ∈ nonZeroDivisors (M R A B) :=
    IsLocalization.nonZeroDivisors_le_comap (shortCubic_markedClosedPrime R A B).asIdeal.primeCompl
      (M R A B) (shortCubic_markChart_Z_regular R A B)
  have hG : j R A B (g R A B) ∈ nonZeroDivisors (M R A B) :=
    (localFactor_unit R A B).mem_nonZeroDivisors
  have h := mul_mem hz hG
  rw [localFactor_eq, mem_nonZeroDivisors_iff_right] at h
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  apply h a
  calc
    a * t R A B ^ 3 = (a * t R A B) * t R A B ^ 2 := by ring
    _ = 0 := by rw [ha, zero_mul]

/-- The actual Z-complement inside the marked local chart inverts its original parameter. -/
abbrev ShortCubicMarkedPuncturedRing := Localization.Away (t R A B)

private abbrev L := ShortCubicMarkedPuncturedRing R A B
private abbrev l := algebraMap (M R A B) (L R A B)

theorem shortCubic_markedPunctured_injective : Function.Injective (l R A B) :=
  IsLocalization.injective (M := Submonoid.powers (t R A B)) (L R A B) (by
    rintro x ⟨n, rfl⟩
    exact pow_mem (parameter_regular R A B) n)

private theorem localizedZ_unit : IsUnit (l R A B (j R A B (z R A B))) := by
  have h := congrArg (l R A B) (localFactor_eq R A B)
  rw [map_mul, map_pow] at h
  have hU : IsUnit (l R A B (t R A B)) := IsLocalization.Away.algebraMap_isUnit _
  exact isUnit_of_dvd_unit (show l R A B (j R A B (z R A B)) ∣ l R A B (t R A B) ^ 3 from
    ⟨l R A B (j R A B (g R A B)), h.symm⟩) (hU.pow 3)

omit [IsLocalRing R] in
private theorem markedOverlap_isLocalization :
    let : Algebra (S R A B) (markAffineOverlapRing R A B) :=
      (markIntoAffineOverlap R A B).toAlgebra
    IsLocalization.Away (z R A B) (markAffineOverlapRing R A B) := by
  let : Algebra (S R A B) (markAffineOverlapRing R A B) :=
    (markIntoAffineOverlap R A B).toAlgebra
  have hLocal := Away.isLocalization_mul (variableClass_degree_one R A B 1)
    (variableClass_degree_one R A B 2) (x := markAffineOverlapElement R A B) rfl Nat.one_ne_zero
  simp only [Away.isLocalizationElem, pow_one] at hLocal
  let h : IsLocalization.Away (chartCoordinate R A B 1 2) (markAffineOverlapRing R A B) :=
    hLocal
  exact h

/-- Restriction from the actual original Y/Z overlap to the punctured marked local ring. -/
def shortCubic_overlapToMarkedPunctured : markAffineOverlapRing R A B →+* L R A B := by
  letI : Algebra (S R A B) (markAffineOverlapRing R A B) :=
    (markIntoAffineOverlap R A B).toAlgebra
  letI : IsLocalization.Away (z R A B) (markAffineOverlapRing R A B) :=
    markedOverlap_isLocalization R A B
  exact IsLocalization.Away.lift (g := (l R A B).comp (j R A B))
    (z R A B) (localizedZ_unit R A B)

theorem shortCubic_overlapToMarkedPunctured_mark (a : S R A B) :
    shortCubic_overlapToMarkedPunctured R A B (markIntoAffineOverlap R A B a) =
      l R A B (j R A B a) := by
  let : Algebra (S R A B) (markAffineOverlapRing R A B) :=
    (markIntoAffineOverlap R A B).toAlgebra
  let : IsLocalization.Away (z R A B) (markAffineOverlapRing R A B) :=
    markedOverlap_isLocalization R A B
  exact IsLocalization.Away.lift_eq (S := markAffineOverlapRing R A B)
    (g := (l R A B).comp (j R A B)) (z R A B) (localizedZ_unit R A B) a

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
