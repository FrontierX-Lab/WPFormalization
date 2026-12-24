import Papers.WP.Proof.Spectral.EisensteinConstantTerm.IncomingCuspWave
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialUniform

/-! One physical cutoff leaves all of the original height-one periods untouched. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped Topology MatrixGroups UpperHalfPlane ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private lemma original_initial_height_sq_le {E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ}
    (hE : EisensteinIdentification Γ C E) (j : Fin C.count) (z : ℍ)
    (q : CuspCosets Γ C j) :
    cuspCosetHeight Γ C j q z ^ 2 ≤ (E j 2 (OrbitSurface.projection Γ z)).re := by
  obtain ⟨hSum, hEeq⟩ := hE.1 j 2 (by norm_num) z
  have hTerm (q' : CuspCosets Γ C j) :
      (initialEisensteinTerm Γ C j 2 z q').re = cuspCosetHeight Γ C j q' z ^ 2 := by
    change (((cuspCosetHeight Γ C j q' z : ℝ) : ℂ) ^ (2 : ℂ)).re = _
    rw [Complex.cpow_ofNat, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hReal := Complex.hasSum_re hSum.hasSum
  simp only [hTerm, ← hEeq] at hReal
  exact (hReal.summable.le_tsum q (fun _ _ => sq_nonneg _)).trans_eq hReal.tsum_eq

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A uniform threshold for the exact original cusp powers on any compact set of lifts. -/
theorem exists_native_cusp_cutoff_zero_above_lifted_compact
    {E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ}
    (hE : EisensteinIdentification Γ C E) {K : Set ℍ} (hK : IsCompact K) :
    ∃ T : ℝ, 1≤T ∧ (∀ j, C.height j < T) ∧
      ∀ Y≥T, ∀ j s z, z ∈ K → originalIncomingCuspWave Γ C j s Y (OrbitSurface.projection Γ z) = 0 := by
  classical
  have hBound (j : Fin C.count) :
      ∃ B : ℝ, ∀ z ∈ K, ‖E j 2 (OrbitSurface.projection Γ z)‖ ≤ B :=
    hK.exists_bound_of_continuousOn (initial_eisenstein_lift_continuous Γ C E hE j 2
      (by norm_num)).continuousOn
  choose B hB using hBound
  let K₀ (j : Fin C.count) := max (B j) 0 + C.height j
  let T : ℝ := 1 + ∑ j, K₀ j
  have hKn (j : Fin C.count) : 0 ≤ K₀ j :=
    add_nonneg (le_max_right _ _) (C.height_pos j).le
  have hLe (j : Fin C.count) : K₀ j ≤ ∑ i, K₀ i :=
    Finset.single_le_sum (fun i _ => hKn i) (Finset.mem_univ j)
  have hT : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hKn j)
  have hHeight (j : Fin C.count) : C.height j < T := by
    dsimp only [T, K₀] at hLe ⊢
    linarith only [hLe j, le_max_right (B j) 0]
  refine ⟨T,hT,hHeight,fun Y hY j s z hz => ?_⟩
  change cuspProfile Γ C j (incomingCuspRadialProfile s Y) (OrbitSurface.projection Γ z) = 0
  rw [cuspProfile_projection, cuspProfileUpstairs]
  have hCoset (q : CuspCosets Γ C j) : cuspCosetHeight Γ C j q z ≤ T := by
    have hSq := original_initial_height_sq_le Γ C hE j z q
    have hNorm := Complex.re_le_norm (E j 2 (OrbitSurface.projection Γ z))
    have hBt := hB j z hz
    have hL : B j ≤ T := by
      dsimp only [T, K₀] at hLe ⊢
      linarith only [hLe j, le_max_left (B j) 0, C.height_pos j]
    by_contra! hbad
    have hPos : 0 ≤ cuspCosetHeight Γ C j q z := (UpperHalfPlane.im_pos _).le
    have hM := sq_lt_sq' (by linarith only [hT, hPos]) hbad
    nlinarith only [hSq, hNorm, hBt, hL, hM, hT, mul_nonneg (sub_nonneg.mpr hT) (by linarith only [hT] : 0 ≤ T)]
  simp only [fun q => incomingCuspRadialProfile_zero s ((hCoset q).trans hY),tsum_zero]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The exact original cusp powers can be cut off simultaneously on any compact set of lifts. -/
theorem exists_native_cusp_cutoff_zero_on_lifted_compact
    {E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ}
    (hE : EisensteinIdentification Γ C E) {K : Set ℍ} (hK : IsCompact K) :
    ∃ T : ℝ, (∀ j, C.height j < T) ∧
      ∀ j s z, z ∈ K → originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z) = 0 := by
  obtain ⟨T,_,hT,h⟩ := exists_native_cusp_cutoff_zero_above_lifted_compact Γ C hE hK
  exact ⟨T,hT,h T le_rfl⟩

/-- The same cutoff is zero along each literal original height-one period and for all parameters. -/
theorem exists_native_cutoff_zero_on_height_one_periods
    {E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ}
    (hE : EisensteinIdentification Γ C E) :
    ∃ T : ℝ, (∀ j, C.height j < T) ∧
      ∀ i j s (t : ℝ), t ∈ Icc 0 1 →
        originalIncomingCuspWave Γ C j s T
          (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩) = 0 := by
  let Z (i : Fin C.count) (t : ℝ) := C.scaling i • Cusps.upperPoint t ⟨1, by norm_num⟩
  have hZ (i : Fin C.count) : Continuous (Z i) := by
    apply (isometry_smul ℍ (C.scaling i)).continuous.comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ => (t : ℂ) + 1 * Complex.I)
    exact Complex.continuous_ofReal.add continuous_const
  let K := ⋃ i, Z i '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_Icc.image (hZ i)
  obtain ⟨T, hT, hW⟩ := exists_native_cusp_cutoff_zero_on_lifted_compact Γ C hE hK
  exact ⟨T, hT, fun i j s t ht => hW j s (Z i t) (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)⟩

/-- Every cutoff above the uniform threshold leaves the original height-one periods untouched. -/
theorem exists_native_cutoff_zero_above_height_one_periods
    {E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ}
    (hE : EisensteinIdentification Γ C E) :
    ∃ T : ℝ, 1≤T ∧ (∀ j, C.height j<T) ∧
      ∀ Y≥T, ∀ i j s (t : ℝ), t ∈ Icc 0 1 →
        originalIncomingCuspWave Γ C j s Y
          (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1, by norm_num⟩) = 0 := by
  let Z (i : Fin C.count) (t : ℝ) := C.scaling i • Cusps.upperPoint t ⟨1, by norm_num⟩
  have hZ (i : Fin C.count) : Continuous (Z i) := by
    apply (isometry_smul ℍ (C.scaling i)).continuous.comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ => (t : ℂ) + 1 * Complex.I)
    exact Complex.continuous_ofReal.add continuous_const
  let K := ⋃ i, Z i '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_Icc.image (hZ i)
  obtain ⟨T,hT₀,hT,hW⟩ := exists_native_cusp_cutoff_zero_above_lifted_compact Γ C hE hK
  exact ⟨T,hT₀,hT,fun Y hY i j s t ht => hW Y hY j s (Z i t) (mem_iUnion.mpr ⟨i, t, ht, rfl⟩)⟩

#print axioms exists_native_cutoff_zero_on_height_one_periods

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
