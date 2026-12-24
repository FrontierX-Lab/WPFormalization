import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.CuspTailCover
import Papers.WP.Proof.Spectral.Funnel.Energy.CuspEmbeddedTailDecay
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.QuotientL2Restriction

/-! Fixed-eigenvalue mass cannot escape all compact subsets of the original cofinite quotient. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.CuspFourier

private theorem integral_compl_le_sum_of_cover {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) (hf₀ : ∀ p, 0 ≤ f p)
    {K : Set α} {n : ℕ} {E : Fin n → Set α} (hCover : Kᶜ ⊆ ⋃ j, E j) :
    (∫ p in Kᶜ, f p ∂μ) ≤ ∑ j, ∫ p in E j, f p ∂μ := by
  have hNonneg (S : Set α) : 0 ≤ ∫ p in S, f p ∂μ := integral_nonneg hf₀
  have hSum : 0 ≤ ∑ j, ∫ p in E j, f p ∂μ :=
    Finset.sum_nonneg fun j _ => hNonneg _
  apply (ENNReal.ofReal_le_ofReal_iff hSum).mp
  simp only [ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall hf₀),
    ENNReal.ofReal_sum_of_nonneg (fun j (_ : j ∈ Finset.univ) => hNonneg _)]
  calc
    (∫⁻ p in Kᶜ, ENNReal.ofReal (f p) ∂μ) ≤
        ∫⁻ p in ⋃ j, E j, ENNReal.ofReal (f p) ∂μ := lintegral_mono_set hCover
    _ ≤ ∑' j, ∫⁻ p in E j, ENNReal.ofReal (f p) ∂μ := lintegral_iUnion_le _ _
    _ = ∑ j, ∫⁻ p in E j, ENNReal.ofReal (f p) ∂μ := tsum_fintype _

private theorem compact_cutoff_exponential (n : ℕ) (k : ℝ) (hk : 0 < k) :
    ∃ d : ℝ, 0 ≤ d ∧ (n : ℝ) * Real.exp (-2 * k * d) ≤ 1 / 2 := by
  let d := (2 * ((n : ℝ) + 1)) / (2 * k)
  have hd : 0 ≤ d := by positivity
  have hArg : -2 * k * d = -(2 * ((n : ℝ) + 1)) := by
    dsimp [d]
    field_simp [hk.ne']
  refine ⟨d, hd, ?_⟩
  rw [hArg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h := Real.add_one_le_exp (2 * ((n : ℝ) + 1))
  linarith

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

set_option maxHeartbeats 1200000 in
-- The proof packages both genuine cusp spectral regimes and the absolute area bound.
/-- Every actual smooth eigensection at the fixed real eigenvalue has at most
one half of its square mass outside one chosen compact subset. -/
theorem exists_compact_eigensection_tail_mass_le (β : ℝ) :
    ∃ K : Set (ActualPDE.Surface Γ), IsCompact K ∧
      ∀ u : ActualPDE.Surface Γ → ℂ, ∀ hu : ActualPDE.IsEigenSection Γ β u,
      (∫ p in Kᶜ, ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) ≤
        (1 / 2) * ‖hu.1.2.toLp u‖ ^ 2 := by
  let μ := ActualPDE.surfaceArea Γ
  have hf : OrbitSurface.area Γ univ ≠ ⊤ := measure_ne_top μ _
  let C := Cusps.canonicalCuspAtlas Γ hf
  let k := if β < 1 / 4 then Real.sqrt (1 / 4 - β) else 1
  have hk : 0 < k := by
    dsimp [k]
    split_ifs with h
    · exact Real.sqrt_pos.mpr (sub_pos.mpr h)
    · exact zero_lt_one
  obtain ⟨d, hd, hDecay⟩ := compact_cutoff_exponential C.count k hk
  let Y (j : Fin C.count) := max (C.height j) (Real.sqrt (|β| + 1))
  have hCY (j : Fin C.count) : C.height j ≤ Y j := le_max_left _ _
  have hY (j : Fin C.count) : 0 < Y j := (C.height_pos j).trans_le (hCY j)
  have hPotential (j : Fin C.count) : 1 ≤ 1 / 4 - β + 4 * Real.pi ^ 2 * (Y j) ^ 2 := by
    have hSqrt := pow_le_pow_left₀ (Real.sqrt_nonneg (|β| + 1))
      (le_max_right (C.height j) (Real.sqrt (|β| + 1))) 2
    rw [Real.sq_sqrt (by positivity)] at hSqrt
    have hPi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hMul := mul_le_mul_of_nonneg_right hPi (sq_nonneg (Y j))
    rw [one_mul] at hMul
    linarith [le_abs_self β]
  let E (j : Fin C.count) (H : ℝ) := OrbitSurface.projection Γ ''
    ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 H)
  obtain ⟨K, hK, hCover⟩ := Cusps.exists_compact_compl_subset_raised_cusp_strips Γ C
    (fun j => Y j * Real.exp d)
  refine ⟨K, hK, ?_⟩
  intro u hu
  let M : ℝ := ‖hu.1.2.toLp u‖ ^ 2
  have hM : 0 ≤ M := sq_nonneg _
  have hI : Integrable (fun p => ‖u p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.1.2.aestronglyMeasurable).mp hu.1.2
  have hLow (j : Fin C.count) : (∫ p in E j (Y j), ‖u p‖ ^ 2 ∂μ) ≤ M := by
    unfold M
    rw [complexLp_norm_sq_eq_integral hu.1.2]
    exact setIntegral_le_integral hI (Eventually.of_forall fun _ => sq_nonneg _)
  have hHigh (j : Fin C.count) :
      (∫ p in E j (Y j * Real.exp d), ‖u p‖ ^ 2 ∂μ) ≤
        Real.exp (-2 * k * d) * ∫ p in E j (Y j), ‖u p‖ ^ 2 ∂μ := by
    have hFrame := atlas_generator_signed_frame Γ C j
    have hInj := Cusps.cusp_atlas_projection_injOn_raised_strip Γ C j (Y j) (hCY j)
    by_cases hb : β < 1 / 4
    · have hkEq : 1 / 4 - k ^ 2 = β := by
        rw [show k = Real.sqrt (1 / 4 - β) from ite_eq_left hb, Real.sq_sqrt (sub_nonneg.mpr hb.le)]
        ring
      exact actual_cusp_tail_mass_decay Γ u (C.scaling j) (Y j) (hY j) (C.generator j)
        hFrame k hk (hkEq.symm ▸ hu) hInj d hd
    · have h := actual_cusp_embedded_tail_mass_decay_c2 Γ u (C.scaling j) (Y j) (hY j)
        (C.generator j) hFrame β (le_of_not_gt hb) (isC2EigenSection_of_smooth Γ hu)
        hInj (hPotential j) d hd
      simpa only [k, ite_eq_right hb, mul_one] using h
  calc
    (∫ p in Kᶜ, ‖u p‖ ^ 2 ∂μ) ≤ ∑ j, ∫ p in E j (Y j * Real.exp d), ‖u p‖ ^ 2 ∂μ :=
      integral_compl_le_sum_of_cover hI (fun _ => sq_nonneg _) hCover
    _ ≤ ∑ _ : Fin C.count, Real.exp (-2 * k * d) * M :=
      Finset.sum_le_sum fun j _ =>
        (hHigh j).trans (mul_le_mul_of_nonneg_left (hLow j) (Real.exp_nonneg _))
    _ ≤ (1 / 2) * M := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hDecay hM

/-- Every actual eigenfunction in a bounded embedded spectral band has a
uniformly small mass on sufficiently high original cusp tails. Both the
compact set and the cutoff height are common to the entire band. -/
theorem exists_compact_embedded_eigensection_tail_mass_le
    (R ε : ℝ) (hR : 1/4 ≤ R) (hε : 0 < ε) :
    ∃ K : Set (ActualPDE.Surface Γ), IsCompact K ∧
      ∀ β ∈ Icc (1/4 : ℝ) R, ∀ u : ActualPDE.Surface Γ → ℂ,
        ∀ hu : ActualPDE.IsEigenSection Γ β u,
        (∫ p in Kᶜ, ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) ≤ ε * ‖hu.1.2.toLp u‖ ^ 2 := by
  let μ := ActualPDE.surfaceArea Γ
  have hf : OrbitSurface.area Γ univ ≠ ⊤ := measure_ne_top μ _
  let C := Cusps.canonicalCuspAtlas Γ hf
  let D := ((C.count : ℝ)+1)/ε
  have hD : 0 ≤ D := by positivity
  have hDecay : (C.count : ℝ) * Real.exp (-2 * D) ≤ ε := by
    rw [show -2 * D = -(2 * D) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    have hExp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * D)) hε.le
    have hD' : ε * (2 * D) = 2 * ((C.count : ℝ)+1) := by
      dsimp [D]
      field_simp
    nlinarith only [hExp, hD', Nat.cast_nonneg (α := ℝ) C.count, hε]
  let Y (j : Fin C.count) := max (C.height j) (Real.sqrt (R+1))
  have hCY (j : Fin C.count) : C.height j ≤ Y j := le_max_left _ _
  have hY (j : Fin C.count) : 0 < Y j := (C.height_pos j).trans_le (hCY j)
  have hRSq (j : Fin C.count) : R + 1 ≤ (Y j)^2 := by
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg (R+1))
      (le_max_right (C.height j) (Real.sqrt (R+1))) 2
    rwa [Real.sq_sqrt (by linarith only [hR])] at hs
  have hPotential (j : Fin C.count) (β : ℝ) (hβ : β ≤ R) :
      1 ≤ 1/4 - β + 4 * Real.pi ^ 2 * (Y j)^2 := by
    have hPi : 1 ≤ 4 * Real.pi^2 := by nlinarith [Real.pi_gt_three]
    have hI := mul_le_mul_of_nonneg_right hPi (sq_nonneg (Y j))
    rw [one_mul] at hI
    linarith only [hRSq j, hI, hβ]
  let U (j : Fin C.count) (H : ℝ) := OrbitSurface.projection Γ ''
    ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 H)
  obtain ⟨K,hK,hCover⟩ := Cusps.exists_compact_compl_subset_raised_cusp_strips Γ C
    (fun j => Y j * Real.exp D)
  refine ⟨K,hK,?_⟩
  intro β hβ u hu
  let M : ℝ := ‖hu.1.2.toLp u‖^2
  have hM : 0 ≤ M := sq_nonneg _
  have hI : Integrable (fun p => ‖u p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.1.2.aestronglyMeasurable).mp hu.1.2
  have hLow (j : Fin C.count) : (∫ p in U j (Y j), ‖u p‖ ^ 2 ∂μ) ≤ M := by
    unfold M
    rw [complexLp_norm_sq_eq_integral hu.1.2]
    exact setIntegral_le_integral hI (Eventually.of_forall fun _ => sq_nonneg _)
  have hHigh (j : Fin C.count) :
      (∫ p in U j (Y j * Real.exp D), ‖u p‖ ^ 2 ∂μ) ≤
        Real.exp (-2 * D) * ∫ p in U j (Y j), ‖u p‖ ^ 2 ∂μ := by
    have hFrame := atlas_generator_signed_frame Γ C j
    have hInj := Cusps.cusp_atlas_projection_injOn_raised_strip Γ C j (Y j) (hCY j)
    exact actual_cusp_embedded_tail_mass_decay_c2 Γ u (C.scaling j) (Y j) (hY j)
      (C.generator j) hFrame β hβ.1 (isC2EigenSection_of_smooth Γ hu) hInj (hPotential j β hβ.2) D hD
  calc
    (∫ p in Kᶜ, ‖u p‖ ^ 2 ∂μ) ≤ ∑ j, ∫ p in U j (Y j * Real.exp D), ‖u p‖ ^ 2 ∂μ :=
      integral_compl_le_sum_of_cover hI (fun _ => sq_nonneg _) hCover
    _ ≤ ∑ _ : Fin C.count, Real.exp (-2 * D) * M :=
      Finset.sum_le_sum fun j _ => (hHigh j).trans (mul_le_mul_of_nonneg_left (hLow j) (Real.exp_nonneg _))
    _ ≤ ε * M := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hDecay hM

end WP.V5.Task2.CriticalMoving.ActualOperator
