module

public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Tactic.GCongr

/-! Pair kernel for the endpoints of a Doeblin block. -/

public section

noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace WP.Probability.DoeblinPathCouplingProposal

variable {E : Type*} [MeasurableSpace E]

/-- The normalized residual is defined row by row using subtraction of
finite measures. The pointwise minorization makes measurable-set evaluation
a subtraction of measurable functions. -/
theorem exists_minorization_residual
    (ν : Measure E) [IsProbabilityMeasure ν] (P : Kernel E E) [IsMarkovKernel P]
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hMinor : ∀ x, ENNReal.ofReal ε • ν ≤ P x) :
    ∃ R : Kernel E E, IsMarkovKernel R ∧
      ∀ x, ENNReal.ofReal (1 - ε) • R x + ENNReal.ofReal ε • ν = P x := by
  let c := ENNReal.ofReal (1 - ε)
  let a := ENNReal.ofReal ε
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hε₁)).ne'
  have hcTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have haTop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hSum : c + a = 1 := by
    change ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε₁.le) hε.le]
    simp
  let _ : IsFiniteMeasure (a • ν) :=
    ⟨by
      simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact lt_top_iff_ne_top.mpr haTop⟩
  let R : Kernel E E := ⟨fun x => c⁻¹ • (P x - a • ν), by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hFun : (fun x => (c⁻¹ • (P x - a • ν)) s) =
        (fun x => c⁻¹ * (P x s - a * ν s)) := by
      funext x
      have hx : a • ν ≤ P x := hMinor x
      rw [Measure.smul_apply, smul_eq_mul, Measure.sub_apply hs hx, Measure.smul_apply, smul_eq_mul]
    rw [hFun]
    exact ((Kernel.measurable_coe P hs).sub measurable_const).const_mul _⟩
  have row (x : E) : c • R x + a • ν = P x := by
    change c • (c⁻¹ • (P x - a • ν)) + a • ν = P x
    rw [smul_smul, ENNReal.mul_inv_cancel hc hcTop, one_smul,
      Measure.sub_add_cancel_of_le (hMinor x)]
  have hMarkov : IsMarkovKernel R := ⟨fun x => by
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure E => μ univ) (row x)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
    have hMul : c * R x univ = c * 1 := by
      simpa only [mul_one] using (ENNReal.add_left_inj haTop).mp (h.trans hSum.symm)
    have hEq := congrArg (fun t : ℝ≥0∞ => c⁻¹ * t) hMul
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc hcTop, one_mul] using hEq⟩
  exact ⟨R, hMarkov, row⟩

/-- Equality of endpoint pairs is absorbing. Before meeting, the same draw
from the minorizing law is used with probability ε, and otherwise the two
normalized residuals are drawn independently. -/
theorem exists_endpoint_coupling [MeasurableEq E]
    (ν : Measure E) [IsProbabilityMeasure ν] (P : Kernel E E) [IsMarkovKernel P]
    (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hMinor : ∀ x, ENNReal.ofReal ε • ν ≤ P x) :
    ∃ (R : Kernel E E) (L : Kernel (E × E) (E × E)),
      IsMarkovKernel R ∧ IsMarkovKernel L ∧
      (∀ z : E × E, z.1 = z.2 → L z = (P z.1).map Function.diag) ∧
      (∀ z : E × E, z.1 ≠ z.2 →
        L z = ENNReal.ofReal (1 - ε) • (R z.1).prod (R z.2) +
          ENNReal.ofReal ε • ν.map Function.diag) ∧
      (∀ z : E × E, (L z).map Prod.fst = P z.1) ∧
      (∀ z : E × E, (L z).map Prod.snd = P z.2) ∧
      (∀ z : E × E, L z {w : E × E | w.1 ≠ w.2} ≤
        ENNReal.ofReal (1 - ε) * ({w : E × E | w.1 ≠ w.2} : Set (E × E)).indicator
          (fun _ => (1 : ℝ≥0∞)) z) := by
  classical
  obtain ⟨R, hR, hRow⟩ := exists_minorization_residual ν P ε hε hε₁ hMinor
  let _ : IsMarkovKernel R := hR
  let c := ENNReal.ofReal (1 - ε)
  let a := ENNReal.ofReal ε
  let equal : Set (E × E) := {z | z.1 = z.2}
  let unequal : Set (E × E) := {z | z.1 ≠ z.2}
  have hEqual : MeasurableSet equal := measurableSet_eq_fun measurable_fst measurable_snd
  have hUnequal : MeasurableSet unequal := hEqual.compl
  have hDiag : Measurable (Function.diag : E → E × E) := measurable_id.prodMk measurable_id
  let leftR : Kernel (E × E) E := R.comap Prod.fst measurable_fst
  let rightR : Kernel (E × E) E := R.comap Prod.snd measurable_snd
  let sync : Kernel (E × E) (E × E) := (P.comap Prod.fst measurable_fst).map Function.diag
  let residualProd := leftR ×ₖ rightR
  let mix : Kernel (E × E) (E × E) := ⟨fun z => c • residualProd z + a • ν.map Function.diag, by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe residualProd hs).const_mul c).add measurable_const⟩
  let L := Kernel.piecewise hEqual sync mix
  have hSync (z : E × E) (hz : z.1 = z.2) : L z = (P z.1).map Function.diag := by
    change (if z ∈ equal then sync z else mix z) = _
    rw [ite_eq_left (show z ∈ equal from hz)]
    exact Kernel.map_apply _ hDiag z
  have hMix (z : E × E) (hz : z.1 ≠ z.2) :
      L z = c • (R z.1).prod (R z.2) + a • ν.map Function.diag := by
    change (if z ∈ equal then sync z else mix z) = _
    rw [ite_eq_right (show z ∉ equal from hz)]
    change c • (leftR ×ₖ rightR) z + a • ν.map Function.diag = _
    rw [Kernel.prod_apply]
    rfl
  have hDiagFst (μ : Measure E) : (μ.map Function.diag).map Prod.fst = μ := by
    rw [Measure.map_map measurable_fst hDiag]
    exact Measure.map_id
  have hDiagSnd (μ : Measure E) : (μ.map Function.diag).map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd hDiag]
    exact Measure.map_id
  have hFst (z : E × E) : (L z).map Prod.fst = P z.1 := by
    by_cases hz : z.1 = z.2
    · rw [hSync z hz, hDiagFst]
    · rw [hMix z hz, Measure.map_add _ _ measurable_fst,
        Measure.map_smul c measurable_fst.aemeasurable,
        Measure.map_smul a measurable_fst.aemeasurable,
        Measure.map_fst_prod, measure_univ, one_smul, hDiagFst]
      exact hRow z.1
  have hSnd (z : E × E) : (L z).map Prod.snd = P z.2 := by
    by_cases hz : z.1 = z.2
    · rw [hSync z hz, hDiagSnd, hz]
    · rw [hMix z hz, Measure.map_add _ _ measurable_snd,
        Measure.map_smul c measurable_snd.aemeasurable,
        Measure.map_smul a measurable_snd.aemeasurable,
        Measure.map_snd_prod, measure_univ, one_smul, hDiagSnd]
      exact hRow z.2
  have hL : IsMarkovKernel L := ⟨fun z => ⟨by
    have he := congrArg (fun μ : Measure E => μ univ) (hFst z)
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]
      using he⟩⟩
  have hDiagMass (μ : Measure E) : μ.map Function.diag unequal = 0 := by
    rw [Measure.map_apply hDiag hUnequal]
    have he : Function.diag ⁻¹' unequal = ∅ := by
      ext x
      simp [unequal, Function.diag]
    rw [he, measure_empty]
  refine ⟨R, L, hR, hL, hSync, hMix, hFst, hSnd, ?_⟩
  intro z
  change L z unequal ≤ c * unequal.indicator (fun _ => (1 : ℝ≥0∞)) z
  by_cases hz : z.1 = z.2
  · rw [hSync z hz, hDiagMass]
    exact zero_le
  · have hzu : z ∈ unequal := hz
    rw [hMix z hz, Set.indicator_of_mem hzu]
    calc
      _ = c * ((R z.1).prod (R z.2)) unequal := by
        simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, hDiagMass,
          mul_zero, add_zero]
      _ ≤ c * 1 := by
        have hProb : ((R z.1).prod (R z.2)) unequal ≤ 1 := prob_le_one
        gcongr

/-- The Markov chain of endpoints loses at least an ε-fraction of the
remaining off-diagonal mass at each step. -/
theorem endpoint_mismatch_geometric [MeasurableEq E]
    (L : Kernel (E × E) (E × E)) (c : ℝ≥0∞)
    (hStep : ∀ z : E × E, L z {w : E × E | w.1 ≠ w.2} ≤
      c * ({w : E × E | w.1 ≠ w.2} : Set (E × E)).indicator (fun _ => (1 : ℝ≥0∞)) z)
    (μ : Measure (E × E)) [IsProbabilityMeasure μ] (n : ℕ) :
    ((L ^ n : Kernel (E × E) (E × E)) ∘ₘ μ) {z : E × E | z.1 ≠ z.2} ≤ c ^ n := by
  let unequal : Set (E × E) := {z | z.1 ≠ z.2}
  have hUnequal : MeasurableSet unequal :=
    (measurableSet_eq_fun (measurable_fst : Measurable (Prod.fst : E × E → E)) measurable_snd).compl
  change ((L ^ n : Kernel (E × E) (E × E)) ∘ₘ μ) unequal ≤ c ^ n
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show (1 : Kernel (E × E) (E × E)) = Kernel.id from rfl, Measure.id_comp]
    exact prob_le_one
  | succ n ih =>
    rw [pow_succ']
    change ((L ∘ₖ (L ^ n : Kernel (E × E) (E × E))) ∘ₘ μ) unequal ≤ c ^ (n + 1)
    rw [← Measure.comp_assoc, Measure.bind_apply hUnequal (Kernel.aemeasurable L)]
    calc
      _ ≤ ∫⁻ z, c * unequal.indicator (fun _ => (1 : ℝ≥0∞)) z
          ∂((L ^ n : Kernel (E × E) (E × E)) ∘ₘ μ) := lintegral_mono hStep
      _ = c * ((L ^ n : Kernel (E × E) (E × E)) ∘ₘ μ) unequal := by
        rw [lintegral_const_mul c (measurable_const.indicator hUnequal),
          lintegral_indicator hUnequal, lintegral_const, Measure.restrict_apply_univ, one_mul]
      _ ≤ c * c ^ n := by gcongr
      _ = c ^ (n + 1) := (pow_succ' c n).symm

/-- The same bound in the exact real-valued form used for the path tail. -/
theorem endpoint_mismatch_geometric_real [MeasurableEq E]
    (L : Kernel (E × E) (E × E)) (ε : ℝ) (hε : ε ≤ 1)
    (hStep : ∀ z : E × E, L z {w : E × E | w.1 ≠ w.2} ≤
      ENNReal.ofReal (1 - ε) *
        ({w : E × E | w.1 ≠ w.2} : Set (E × E)).indicator (fun _ => (1 : ℝ≥0∞)) z)
    (μ : Measure (E × E)) [IsProbabilityMeasure μ] (n : ℕ) :
    ((L ^ n : Kernel (E × E) (E × E)) ∘ₘ μ).real {z : E × E | z.1 ≠ z.2} ≤
      (1 - ε) ^ n := by
  rw [measureReal_def]
  have h := endpoint_mismatch_geometric L (ENNReal.ofReal (1 - ε)) hStep μ n
  have hb := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hε)] using hb


end WP.Probability.DoeblinPathCouplingProposal
