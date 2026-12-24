import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CenteredTrialNorm
import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant

/-! The P.2 trial equals 1 minus the opened cutoff on its cap and is
zero on the rest of the surface. Its mean and squared L² mass are
computed using actual area, including the cutoff support loss. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

namespace WP.V5.DenseGeometry
open WP.V5.Task2.CriticalMoving

def capTrialValue {X : Type*} (S : Set X) (φ : X → ℝ) : X → ℝ :=
  S.indicator (fun x => 1-φ x)

def capTrial {X : Type*} (S : Set X) (φ : X → ℝ) : X → ℂ :=
  fun x => (capTrialValue S φ x : ℂ)

private theorem capTrialValue_nonneg {X : Type*} {S : Set X} {φ : X → ℝ}
    (hφ : ∀ x ∈ S, φ x ≤ 1) (x : X) : 0 ≤ capTrialValue S φ x := by
  by_cases hx : x ∈ S
  · simpa only [capTrialValue,indicator_of_mem hx,sub_nonneg] using hφ x hx
  · simp only [capTrialValue,indicator_of_notMem hx,le_refl]

private theorem capTrialValue_le_indicator {X : Type*} {S : Set X} {φ : X → ℝ}
    (hφ : ∀ x ∈ S, 0 ≤ φ x) (x : X) : capTrialValue S φ x ≤ S.indicator 1 x := by
  by_cases hx : x ∈ S
  · simpa only [capTrialValue,indicator_of_mem hx,Pi.one_apply,sub_le_self_iff] using hφ x hx
  · simp only [capTrialValue,indicator_of_notMem hx,le_refl]

private theorem capTrialValue_bound {X : Type*} {S : Set X} {φ : X → ℝ}
    (hφ : ∀ x ∈ S, 0 ≤ φ x) (x : X) : capTrialValue S φ x ≤ 1 := by
  refine (capTrialValue_le_indicator hφ x).trans ?_
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

private theorem measurable_capTrialValue {X : Type*} [MeasurableSpace X]
    {S : Set X} (hS : MeasurableSet S) {φ : X → ℝ} (hφ : Measurable φ) :
    Measurable (capTrialValue S φ) := (measurable_const.sub hφ).indicator hS

/-- The actual zero-extended cutoff is bounded and belongs to L² by
finite total area. The range condition is needed only on the cap. -/
theorem capTrial_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} (hS : MeasurableSet S) {φ : X → ℝ} (hφ : Measurable φ)
    (hR : ∀ x ∈ S, 0 ≤ φ x ∧ φ x ≤ 1) : MemLp (capTrial S φ) 2 μ := by
  apply MemLp.ofReal
  change MemLp (capTrialValue S φ) 2 μ
  refine MemLp.of_bound (measurable_capTrialValue hS hφ).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (capTrialValue_nonneg (fun q hq => (hR q hq).2) x)]
    exact capTrialValue_bound (fun q hq => (hR q hq).1) x

/-- The exact loss in the P.2 unit trial norm is at most the measure of
the opened cutoff support on the cap. There is no square-root loss in
the first moment against the global constant. -/
theorem capTrial_norm_mass {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} (hS : MeasurableSet S) {φ : X → ℝ} (hφ : Measurable φ)
    (hR : ∀ x ∈ S, 0 ≤ φ x ∧ φ x ≤ 1) (hU : MemLp (capTrial S φ) 2 μ)
    (hOne : MemLp (fun _ : X => (1:ℂ)) 2 μ) :
    μ.real S - μ.real (S ∩ Function.support φ) ≤ ‖hU.toLp (capTrial S φ)‖^2 ∧
      ‖inner ℂ (hOne.toLp (fun _=>1)) (hU.toLp (capTrial S φ))‖ ≤ μ.real S := by
  let F := capTrialValue S φ
  let U := hU.toLp (capTrial S φ)
  let one := hOne.toLp (fun _=>1)
  have hF0 (x : X) : 0 ≤ F x := capTrialValue_nonneg (fun q hq => (hR q hq).2) x
  have hF1 (x : X) : F x ≤ 1 := capTrialValue_bound (fun q hq => (hR q hq).1) x
  have hFm : Measurable F := measurable_capTrialValue hS hφ
  have hFI : Integrable F μ := by
    refine (MemLp.of_bound (p:=1) hFm.aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)).integrable le_rfl
    rw [Real.norm_of_nonneg (hF0 x)]
    exact hF1 x
  have hFSI : Integrable (fun x => F x ^ 2) μ := by
    have h := hFI.bdd_mul (g:=F) (f:=F) hFm.aestronglyMeasurable
      (c:=1) (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hF0 x)]; exact hF1 x)
    simpa only [pow_two] using h
  have hSelf : ‖U‖^2 = ∫ x, F x^2 ∂μ := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ), L2.inner_def]
    have hg : (fun x => inner ℂ (U x) (U x)) =ᵐ[μ] (fun x => ((F x^2:ℝ):ℂ)) := by
      filter_upwards [hU.coeFn_toLp] with x hx
      change U x = (F x:ℂ) at hx
      rw [hx,RCLike.inner_apply]
      simp [pow_two,Complex.ofReal_mul]
    rw [integral_congr_ae hg,integral_complex_ofReal]
    exact Complex.ofReal_re _
  have hMean : inner ℂ one U = Complex.ofReal (∫ x, F x ∂μ) := by
    rw [L2.inner_def,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hOne.coeFn_toLp,hU.coeFn_toLp] with x h1 h2
    change one x = 1 at h1
    change U x = (F x:ℂ) at h2
    rw [h1,h2,RCLike.inner_apply,map_one,mul_one]
  have hBad : MeasurableSet (S ∩ Function.support φ) :=
    hS.inter (measurableSet_eq_fun hφ measurable_const).compl
  let clean := S \ (S ∩ Function.support φ)
  have hClean : MeasurableSet clean := hS.diff hBad
  constructor
  · rw [← measureReal_sdiff inter_subset_left hBad,hSelf,← integral_indicator_one hClean]
    apply integral_mono (integrable_const (1:ℝ) |>.indicator hClean) hFSI
    intro x
    by_cases hx : x ∈ clean
    · have hφx : φ x = 0 := by
        by_contra hn
        exact hx.2 ⟨hx.1,hn⟩
      change clean.indicator 1 x ≤ (S.indicator (fun q => 1-φ q) x)^2
      simp [hx,hx.1,hφx]
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  · rw [hMean,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg hF0),
      ← integral_indicator_one hS]
    exact integral_mono hFI (integrable_const (1:ℝ) |>.indicator hS)
      (capTrialValue_le_indicator (fun q hq => (hR q hq).1))

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The total area is exactly the square of the global constant's L²
norm, in the native quotient and its native area measure. -/
theorem actual_oneL2_sq_eq_area :
    ‖ActualOperator.oneL2 Γ‖^2 = (ActualPDE.surfaceArea Γ).real univ := by
  let μ := ActualPDE.surfaceArea Γ
  let c := ActualOperator.oneL2 Γ
  have hC : ⇑c =ᵐ[μ] (fun _ : ActualPDE.Surface Γ => (1:ℂ)) :=
    MemLp.coeFn_toLp (memLp_const (μ:=μ) (p:=2) (1:ℂ))
  change ‖c‖^2 = μ.real univ
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),L2.inner_def]
  have hc : (fun x => inner ℂ (c x) (c x)) =ᵐ[μ] (fun _=>1) := by
    filter_upwards [hC] with x hx
    rw [hx,RCLike.inner_apply,map_one,mul_one]
  rw [integral_congr_ae hc,integral_const]
  simp [Complex.real_smul]

end WP.V5.DenseGeometry
