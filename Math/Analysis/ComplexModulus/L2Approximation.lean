module

public import Math.Analysis.ComplexModulus.SmoothApproximation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The complex-valued modulus contracts L² distances, and the smooth
approximation converges on each of the original compactly supported tests. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace WP.Analysis

def modulusValue (z : ℂ) : ℂ := (‖z‖ : ℂ)

theorem continuous_modulusValue : Continuous modulusValue :=
  Complex.continuous_ofReal.comp continuous_norm

theorem norm_modulusValue (z : ℂ) : ‖modulusValue z‖ = ‖z‖ :=
  Complex.norm_of_nonneg (norm_nonneg z)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem memLp_modulus {u : X → ℂ} (hu : MemLp u 2 μ) :
    MemLp (modulusValue ∘ u) 2 μ :=
  hu.of_le (continuous_modulusValue.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun x => (norm_modulusValue (u x)).le)

theorem norm_modulus_toLp {u : X → ℂ} (hu : MemLp u 2 μ) :
    ‖(memLp_modulus hu).toLp (modulusValue ∘ u)‖ = ‖hu.toLp u‖ := by
  rw [Lp.norm_toLp,Lp.norm_toLp]
  congr 1
  exact eLpNorm_congr_norm_ae (memLp_modulus hu).aestronglyMeasurable hu.aestronglyMeasurable
    (Eventually.of_forall fun x => norm_modulusValue (u x))

theorem modulus_toLp_dist_le {u v : X → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    dist ((memLp_modulus hu).toLp (modulusValue ∘ u))
      ((memLp_modulus hv).toLp (modulusValue ∘ v)) ≤ dist (hu.toLp u) (hv.toLp v) := by
  rw [Lp.dist_edist,Lp.dist_edist,Lp.edist_toLp_toLp,Lp.edist_toLp_toLp]
  apply ENNReal.toReal_mono (hu.sub hv).eLpNorm_ne_top
  apply eLpNorm_mono ((memLp_modulus hu).sub (memLp_modulus hv)).aestronglyMeasurable
  intro x
  change ‖(‖u x‖ : ℂ) - (‖v x‖ : ℂ)‖ ≤ ‖u x - v x‖
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

private theorem smooth_modulus_pointwise_difference {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖(smoothModulus ε z : ℂ) - modulusValue z‖ ≤ ε := by
  rw [modulusValue, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (smoothModulus_le_norm hε z))]
  simpa only [neg_sub] using norm_sub_smoothModulus_le (ε := ε) z

/-- For a given original compact support, a positive regularization scale
can be taken to give any prescribed actual L² error. -/
theorem exists_smooth_modulus_toLp_dist_lt [TopologicalSpace X] [BorelSpace X]
    [T2Space X] [IsFiniteMeasureOnCompacts μ]
    {u : X → ℂ} (hu : MemLp u 2 μ) (hC : HasCompactSupport u)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ hM : MemLp (fun x => (smoothModulus ε (u x) : ℂ)) 2 μ,
      dist (hM.toLp _) ((memLp_modulus hu).toLp _) < η := by
  let K := tsupport u
  let mass := (μ K) ^ (1 / ((2 : ℝ≥0∞).toReal))
  have hmK : mass ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hC.measure_lt_top.ne
  let ε := η / (mass.toReal + 1)
  have hε : 0 < ε := div_pos hη (by positivity)
  let g := fun x : X => (smoothModulus ε (u x) : ℂ)
  have hReg : Continuous (Complex.ofReal ∘ smoothModulus ε) :=
    Complex.continuous_ofReal.comp (contDiff_smoothModulus hε 1).continuous
  have hg : MemLp g 2 μ := hu.of_le
    (hReg.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      dsimp only [g]
      rw [Complex.norm_of_nonneg (smoothModulus_nonneg hε (u x))]
      exact smoothModulus_le_norm hε (u x))
  refine ⟨ε,hε,hg,?_⟩
  have hBound : eLpNorm (g - modulusValue ∘ u) 2 μ ≤ ENNReal.ofReal ε * mass := by
    calc
      _ ≤ eLpNorm (K.indicator fun _ => ε) 2 μ := by
        apply eLpNorm_mono (hg.sub (memLp_modulus hu)).aestronglyMeasurable
        intro x
        by_cases hK : x ∈ K
        · rw [indicator_of_mem hK, Real.norm_of_nonneg hε.le]
          exact smooth_modulus_pointwise_difference hε (u x)
        · have hx : u x = 0 := image_eq_zero_of_notMem_tsupport hK
          rw [indicator_of_notMem hK]
          simp [g, Function.comp_apply, hx, modulusValue, smoothModulus_zero hε]
      _ ≤ _ := by
        simpa only [mass, Real.enorm_eq_ofReal_abs, abs_of_nonneg hε.le] using
          eLpNorm_indicator_const_le ε (2 : ℝ≥0∞) hC.isClosed.measurableSet.nullMeasurableSet
  rw [Lp.dist_edist,Lp.edist_toLp_toLp]
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmK) hBound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] at hReal
  refine hReal.trans_lt ?_
  have hm := ENNReal.toReal_nonneg (a := mass)
  dsimp only [ε]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < mass.toReal + 1)]
  nlinarith only [hη]

end WP.Analysis
