import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! An absolutely convergent spectral integral from a linear counting
bound and the cubic decay of its multiplier. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open Set MeasureTheory Filter
open scoped ENNReal

/-- Bruin's linear mass bound at the integer cutoffs and cubic decay give a
finite bound for the full positive absolute integral. -/
theorem lintegral_of_linear_spectral_mass {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (energy weight density : Ω → ℝ) (hEnergy : Measurable energy)
    (he : ∀ t, 0 ≤ energy t) (hd : Measurable density)
    (D C : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hDecay : ∀ t, (1+energy t)^3 * |weight t| ≤ D)
    (hMass : ∀ k : ℕ, ∫⁻ t in energy ⁻¹' Iic ((k:ℝ)+1), ENNReal.ofReal (density t) ∂ν ≤
      ENNReal.ofReal (C*((k:ℝ)+1))) :
    (∫⁻ t, ENNReal.ofReal (|weight t| * density t) ∂ν) ≤
      ENNReal.ofReal (∑' k : ℕ, D*C/((k:ℝ)+1)^2) := by
  let S := fun k : ℕ => energy ⁻¹' Ico (k:ℝ) ((k:ℝ)+1)
  let f := fun t => ENNReal.ofReal (|weight t| * density t)
  have hS : (⋃ k, S k) = univ := by
    apply eq_univ_of_forall
    intro t
    exact mem_iUnion.mpr ⟨⌊energy t⌋₊, Nat.floor_le (he t), Nat.lt_floor_add_one _⟩
  have hSlice (k : ℕ) : (∫⁻ t in S k, f t ∂ν) ≤ ENNReal.ofReal (D*C/((k:ℝ)+1)^2) := by
    let c : ℝ := D/((k:ℝ)+1)^3
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hm : MeasurableSet (S k) := hEnergy measurableSet_Ico
    have hLocal : (∫⁻ t in S k, f t ∂ν) ≤
        ∫⁻ t in S k, ENNReal.ofReal c * ENNReal.ofReal (density t) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with t ht
      have hk : (k:ℝ) ≤ energy t := ht.1
      have hP : ((k:ℝ)+1)^3 ≤ (1+energy t)^3 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hk]) _
      have hw : |weight t| ≤ c := by
        apply (le_div_iff₀ (by positivity : (0:ℝ) < ((k:ℝ)+1)^3)).mpr
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hP (abs_nonneg _)).trans (hDecay t)
      change ENNReal.ofReal (|weight t| * density t) ≤ _
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
      gcongr
    calc
      _ ≤ ∫⁻ t in S k, ENNReal.ofReal c * ENNReal.ofReal (density t) ∂ν := hLocal
      _ = ENNReal.ofReal c * ∫⁻ t in S k, ENNReal.ofReal (density t) ∂ν := by
        rw [lintegral_const_mul _ hd.ennreal_ofReal]
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (C*((k:ℝ)+1)) := by
        gcongr
        refine (lintegral_mono' (Measure.restrict_mono (fun t ht => ht.2.le) le_rfl)
          (fun _ => le_rfl)).trans (hMass k)
      _ = _ := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        dsimp [c]
        have hk : (k:ℝ)+1 ≠ 0 := by positivity
        field_simp
  have hSum : Summable (fun k : ℕ => D*C/((k:ℝ)+1)^2) := by
    have hs : Summable (fun k : ℕ => ((k:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    have hShift : Function.Injective (fun k : ℕ => k+1) := fun k l h => Nat.add_right_cancel h
    simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one,div_eq_mul_inv] using
      (hs.comp_injective hShift).mul_left (D*C)
  change (∫⁻ t, f t ∂ν) ≤ _
  calc
    _ = ∫⁻ t in ⋃ k, S k, f t ∂ν := by rw [hS,Measure.restrict_univ]
    _ ≤ ∑' k, ∫⁻ t in S k, f t ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (D*C/((k:ℝ)+1)^2) := ENNReal.tsum_le_tsum hSlice
    _ = _ := (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hSum).symm

/-- The same cutoff mass bound uniformly in the base variable gives
joint absolute integrability on every finite area base. -/
theorem integrable_product_of_linear_spectral_mass {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] (ν : Measure Ω) (μ : Measure X)
    [SFinite ν] [IsFiniteMeasure μ] (energy weight : Ω → ℝ) (density : Ω → X → ℝ)
    (hEnergy : Measurable energy) (hWeight : Measurable weight)
    (hDensity : Measurable (Function.uncurry density))
    (he : ∀ t, 0 ≤ energy t) (hd : ∀ t x, 0 ≤ density t x)
    (D C : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hDecay : ∀ t, (1+energy t)^3 * |weight t| ≤ D)
    (hMass : ∀ x, ∀ k : ℕ, (∫⁻ t in energy ⁻¹' Iic ((k:ℝ)+1),
      ENNReal.ofReal (density t x) ∂ν) ≤ ENNReal.ofReal (C*((k:ℝ)+1))) :
    Integrable (fun z : Ω × X => weight z.1 * density z.1 z.2) (ν.prod μ) := by
  let f := fun z : Ω × X => weight z.1 * density z.1 z.2
  have hf : Measurable f := (hWeight.comp measurable_fst).mul hDensity
  refine ⟨hf.aestronglyMeasurable,?_⟩
  change HasFiniteIntegral f (ν.prod μ)
  rw [hasFiniteIntegral_iff_enorm,lintegral_prod_symm' _ hf.enorm]
  let M := ∑' k : ℕ, D*C/((k:ℝ)+1)^2
  have hX (x : X) : (∫⁻ t, ‖f (t,x)‖ₑ ∂ν) ≤ ENNReal.ofReal M := by
    have hdx : Measurable (fun t : Ω => density t x) :=
      hDensity.comp (measurable_id.prodMk measurable_const)
    have hInt := lintegral_of_linear_spectral_mass ν energy weight (fun t => density t x)
      hEnergy he hdx D C hD hC hDecay (hMass x)
    have hEq : (fun t : Ω => ‖f (t,x)‖ₑ) =
        fun t => ENNReal.ofReal (|weight t| * density t x) := by
      funext t
      change ‖weight t * density t x‖ₑ = ENNReal.ofReal (|weight t| * density t x)
      rw [Real.enorm_eq_ofReal_abs,abs_mul,abs_of_nonneg (hd t x)]
    rw [hEq]
    exact hInt
  apply (lintegral_mono hX).trans_lt
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end WP.V5.AmbientSpectral
