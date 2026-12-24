import Papers.WP.Proof.Analysis.Cohomology.RealDifferentialAlgebra

/-! The actual real cohomology ring injects into its complex-valued counterpart.
If a real form has a complex primitive, averaging that genuine primitive with
its conjugate supplies a real primitive. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveRealCohomology
open ProjectiveWedge Cohomology.ParityDifferential

 def realProjection : TotalForm →ₗ[ℝ] RealTotalForm where
  toFun a := ⟨(1 / 2 : ℝ) • (a + totalConjugation a), by
    change totalConjugation ((1 / 2 : ℝ) • (a + totalConjugation a)) = _
    rw [map_smul, map_add, totalConjugation_involutive]
    congr 1
    exact add_comm _ _⟩
  map_add' a b := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • ((a + b) + totalConjugation (a + b)) =
      (1 / 2 : ℝ) • (a + totalConjugation a) + (1 / 2 : ℝ) • (b + totalConjugation b)
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' r a := by
    apply Subtype.ext
    change (1 / 2 : ℝ) • (r • a + totalConjugation (r • a)) =
      r • ((1 / 2 : ℝ) • (a + totalConjugation a))
    rw [map_smul, ← smul_add, smul_comm]

 theorem realProjection_real (a : RealTotalForm) : realProjection a.val = a := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (a.val + totalConjugation a.val) = a.val
  rw [real_total_fixed, ← two_smul ℝ a.val, smul_smul]
  norm_num

 theorem realProjection_differential (a : TotalForm) :
    realProjection (totalDifferential a) = realDifferential (realProjection a) := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • (totalDifferential a + totalConjugation (totalDifferential a)) =
    totalDifferential ((1 / 2 : ℝ) • (a + totalConjugation a))
  rw [map_smul, map_add, totalConjugation_differential]

 def realEvenInclusion : realProjectiveDGA.evenCycles →ₐ[ℝ] projectiveDGA.evenCycles where
  toFun a := ⟨a.val.val, by
    constructor
    · exact congrArg Subtype.val a.property.1
    · exact congrArg Subtype.val a.property.2⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

 def realToComplexEven : RealProjectiveEvenCohomology →ₐ[ℝ] ProjectiveEvenCohomology :=
  Ideal.Quotient.liftₐ realProjectiveDGA.evenBoundaries
    (projectiveDGA.evenClassMap.comp realEvenInclusion) (by
      rintro a ⟨x, hx⟩
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact ⟨x.val, congrArg Subtype.val hx⟩)

@[simp] theorem realToComplexEven_class (a : realProjectiveDGA.evenCycles) :
    realToComplexEven (realProjectiveDGA.evenClassMap a) =
      projectiveDGA.evenClassMap (realEvenInclusion a) := rfl

/-- Complex exactness of a genuine real form implies real exactness. -/
 theorem realToComplexEven_injective : Function.Injective realToComplexEven := by
  intro x y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ realProjectiveDGA.evenBoundaries x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ realProjectiveDGA.evenBoundaries y
  obtain ⟨v, hv⟩ := (projectiveDGA.evenClassMap_eq_iff (realEvenInclusion a) (realEvenInclusion b)).mp h
  apply (realProjectiveDGA.evenClassMap_eq_iff a b).mpr
  refine ⟨realProjection v, ?_⟩
  change realDifferential (realProjection v) = a.val - b.val
  rw [← realProjection_differential]
  change totalDifferential v = a.val.val - b.val.val at hv
  rw [hv, map_sub, realProjection_real, realProjection_real]

end WP.Geometry.ProjectiveRealCohomology
