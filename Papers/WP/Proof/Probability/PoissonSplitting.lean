import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

noncomputable section
namespace WP.Probability
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical

/-- Counts of a finite iid sample, before randomizing its size. -/
def iidCountLaw {E : Type*} [MeasurableSpace E] {d : ℕ}
    (P : ProbabilityMeasure E) (c : E → Fin d → ℕ) (n : ℕ) :
    ProbabilityMeasure (Fin d → ℕ) :=
  ⟨(Measure.pi (fun _ : Fin n => (P : Measure E))).map (fun x => ∑ j, c (x j)), inferInstance⟩

/-- Counts of a Poisson number of iid observations. -/
def poissonizedCountLaw {E : Type*} [MeasurableSpace E] {d : ℕ}
    (r : ℝ≥0) (P : ProbabilityMeasure E) (c : E → Fin d → ℕ) :
    ProbabilityMeasure (Fin d → ℕ) :=
  ⟨(poissonMeasure r).bind (fun n => (iidCountLaw P c n : Measure (Fin d → ℕ))),
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (Eventually.of_forall fun _ => inferInstance)⟩

lemma integral_bind_countable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Countable A] [MeasurableSingletonClass A] (μ : Measure A) (ν : A → Measure B)
    (f : B → ℂ) (hf : Integrable f (μ.bind ν)) :
    (∫ y, f y ∂μ.bind ν) = ∫ x, ∫ y, f y ∂ν x ∂μ := by
  let κ : Kernel A B := ⟨ν, measurable_of_countable _⟩
  have he : μ.bind ν = (κ ∘ₖ Kernel.const Unit μ) () := by
    exact (Measure.comp_eq_comp_const_apply (μ := μ) (κ := κ))
  rw [he] at hf ⊢
  exact Kernel.integral_comp hf

lemma iidCountLaw_integral_character {E : Type*} [MeasurableSpace E] {d : ℕ}
    (P : ProbabilityMeasure E) (c : E → Fin d → ℕ) (hc : Measurable c)
    (χ : (Fin d → ℕ) → ℂ) (hχ0 : χ 0 = 1)
    (hχadd : ∀ x y, χ (x + y) = χ x * χ y) (n : ℕ) :
    (∫ z, χ z ∂(iidCountLaw P c n : Measure (Fin d → ℕ))) =
      (∫ x, χ (c x) ∂(P : Measure E)) ^ n := by
  have hm : Measurable (fun x : Fin n → E => ∑ j, c (x j)) :=
    Finset.measurable_sum _ (fun j _ => hc.comp (measurable_pi_apply j))
  change (∫ z, χ z ∂(Measure.pi (fun _ : Fin n => (P : Measure E))).map _) = _
  rw [integral_map hm.aemeasurable (measurable_of_countable χ).aestronglyMeasurable]
  have hs (x : Fin n → E) : χ (∑ j, c (x j)) = ∏ j, χ (c (x j)) := by
    have haux (s : Finset (Fin n)) : χ (∑ j ∈ s, c (x j)) = ∏ j ∈ s, χ (c (x j)) := by
      induction s using Finset.induction_on with
      | empty => simpa using hχ0
      | @insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha, hχadd, ih]
    exact haux Finset.univ
  simp_rw [hs]
  simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (ι := Fin n) (fun x => χ (c x)) (μ := (P : Measure E)))

lemma poissonMeasure_integral_pow (r : ℝ≥0) (z : ℂ) :
    (∫ n, z ^ n ∂poissonMeasure r) = Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  calc
    ∑' n, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • z ^ n =
        (Real.exp (-(r : ℝ)) : ℂ) * ∑' n, ((r : ℂ) * z) ^ n / (n.factorial : ℂ) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [Complex.real_smul]
      push_cast
      rw [mul_pow]
      ring
    _ = Complex.exp ((r : ℂ) * (z - 1)) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
        ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring

lemma poissonizedCountLaw_integral_character {E : Type*} [MeasurableSpace E] {d : ℕ}
    (r : ℝ≥0) (P : ProbabilityMeasure E) (c : E → Fin d → ℕ) (hc : Measurable c)
    (χ : (Fin d → ℕ) → ℂ) (hχ0 : χ 0 = 1)
    (hχadd : ∀ x y, χ (x + y) = χ x * χ y) (hχbound : ∀ x, ‖χ x‖ ≤ 1) :
    (∫ z, χ z ∂(poissonizedCountLaw r P c : Measure (Fin d → ℕ))) =
      Complex.exp ((r : ℂ) * ((∫ x, χ (c x) ∂(P : Measure E)) - 1)) := by
  have hi : Integrable χ (poissonizedCountLaw r P c : Measure (Fin d → ℕ)) :=
    Integrable.of_bound (measurable_of_countable χ).aestronglyMeasurable 1
      (Eventually.of_forall hχbound)
  rw [show (poissonizedCountLaw r P c : Measure (Fin d → ℕ)) =
      (poissonMeasure r).bind (fun n => (iidCountLaw P c n : Measure (Fin d → ℕ))) from rfl,
    integral_bind_countable _ _ χ hi]
  simp_rw [iidCountLaw_integral_character P c hc χ hχ0 hχadd]
  exact poissonMeasure_integral_pow r _


/-- The character of the integer count vector associated with a real frequency. -/
def countCharacter {d : ℕ} (t : Fin d → ℝ) (z : Fin d → ℕ) : ℂ :=
  Complex.exp (((∑ i, (z i : ℝ) * t i) : ℝ) * Complex.I)

lemma countCharacter_zero {d : ℕ} (t : Fin d → ℝ) : countCharacter t 0 = 1 := by
  simp [countCharacter]

lemma countCharacter_add {d : ℕ} (t : Fin d → ℝ) (x y : Fin d → ℕ) :
    countCharacter t (x + y) = countCharacter t x * countCharacter t y := by
  simp only [countCharacter, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Complex.ofReal_add, Complex.exp_add]

lemma countCharacter_norm {d : ℕ} (t : Fin d → ℝ) (z : Fin d → ℕ) :
    ‖countCharacter t z‖ = 1 := by
  simp [countCharacter, Complex.norm_exp]

def windowIndicatorVector {E : Type*} {d : ℕ} (B : Fin d → Set E) (x : E) : Fin d → ℕ :=
  fun i => if x ∈ B i then 1 else 0

lemma windowIndicatorVector_measurable {E : Type*} [MeasurableSpace E] {d : ℕ}
    (B : Fin d → Set E) (hB : ∀ i, MeasurableSet (B i)) : Measurable (windowIndicatorVector B) := by
  apply measurable_pi_iff.mpr
  intro i
  exact Measurable.ite (hB i) measurable_const measurable_const

lemma countCharacter_windowIndicator {E : Type*} {d : ℕ} (B : Fin d → Set E)
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j))) (t : Fin d → ℝ) (x : E) :
    countCharacter t (windowIndicatorVector B x) =
      1 + ∑ i, if x ∈ B i then Complex.exp ((t i : ℂ) * Complex.I) - 1 else 0 := by
  by_cases h : ∃ i, x ∈ B i
  · obtain ⟨i, hi⟩ := h
    have hj (j : Fin d) (hne : j ≠ i) : x ∉ B j := by
      intro hx
      exact Set.disjoint_left.mp (hdisj hne) hx hi
    have hs : (∑ j, ((windowIndicatorVector B x j : ℕ) : ℝ) * t j) = t i := by
      rw [Finset.sum_eq_single i]
      · simp [windowIndicatorVector, hi]
      · intro j _ hji
        simp [windowIndicatorVector, hj j hji]
      · simp
    rw [countCharacter, hs, Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      simp [hj j hji]
    · simp
  · have hx (i : Fin d) : x ∉ B i := fun hi => h ⟨i, hi⟩
    simp [countCharacter, windowIndicatorVector, hx]

lemma integral_countCharacter_windowIndicator {E : Type*} [MeasurableSpace E] {d : ℕ}
    (P : ProbabilityMeasure E) (B : Fin d → Set E) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j))) (t : Fin d → ℝ) :
    (∫ x, countCharacter t (windowIndicatorVector B x) ∂(P : Measure E)) =
      1 + ∑ i, ((P (B i) : ℝ) : ℂ) * (Complex.exp ((t i : ℂ) * Complex.I) - 1) := by
  let a : Fin d → ℂ := fun i => Complex.exp ((t i : ℂ) * Complex.I) - 1
  have he (x : E) : countCharacter t (windowIndicatorVector B x) =
      1 + ∑ i, (B i).indicator (fun _ => a i) x := by
    simpa only [Set.indicator_apply, a] using countCharacter_windowIndicator B hdisj t x
  have hi (i : Fin d) : Integrable ((B i).indicator (fun _ : E => a i)) (P : Measure E) :=
    (integrable_const _).indicator (hB i)
  simp_rw [he]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i)]
  simp [integral_const, integral_indicator_const, hB, Complex.real_smul, a]


/-- Characters determine finite measures on the integer lattice. -/
lemma measure_eq_of_countCharacter_integrals {d : ℕ}
    (μ ν : Measure (Fin d → ℕ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : Fin d → ℝ, (∫ z, countCharacter t z ∂μ) = ∫ z, countCharacter t z ∂ν) :
    μ = ν := by
  let e : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) :=
    fun z => WithLp.toLp 2 (fun i => (z i : ℝ))
  have he : MeasurableEmbedding e := by
    constructor
    · intro x y hxy
      funext i
      have hh : (x i : ℝ) = (y i : ℝ) := by
        simpa only [e, PiLp.toLp_apply] using
          congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) hxy
      exact_mod_cast hh
    · exact measurable_of_countable _
    · intro s _
      exact ((Set.to_countable s).image e).measurableSet
  have hchar (Q : Measure (Fin d → ℕ)) (t : EuclideanSpace ℝ (Fin d)) :
      charFun (Q.map e) t = ∫ z, countCharacter (fun i => t i) z ∂Q := by
    rw [charFun_apply, integral_map he.measurable.aemeasurable (by fun_prop)]
    congr 1
    funext z
    simp [countCharacter, e, PiLp.inner_apply, mul_comm]
  apply he.map_injective
  apply Measure.ext_of_charFun
  funext t
  rw [hchar, hchar]
  exact h _

lemma productPoissonMeasure_integral_countCharacter {d : ℕ}
    (rates : Fin d → ℝ≥0) (t : Fin d → ℝ) :
    (∫ z, countCharacter t z ∂productPoissonMeasure rates) =
      ∏ i, Complex.exp ((rates i : ℂ) * (Complex.exp ((t i : ℂ) * Complex.I) - 1)) := by
  have hscalar (i : Fin d) :
      (∫ n : ℕ, Complex.exp ((((n : ℝ) * t i : ℝ) : ℂ) * Complex.I) ∂poissonMeasure (rates i)) =
        Complex.exp ((rates i : ℂ) * (Complex.exp ((t i : ℂ) * Complex.I) - 1)) := by
    have h := charFun_map_cast_poissonMeasure (rates i) (t i)
    rw [charFun_apply, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)] at h
    simpa only [Real.inner_apply] using h
  unfold countCharacter productPoissonMeasure
  simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
    (fun (i : Fin d) (n : ℕ) => Complex.exp ((((n : ℝ) * t i : ℝ) : ℂ) * Complex.I))]
  exact Finset.prod_congr rfl (fun i _ => hscalar i)

/-- Poisson splitting for arbitrary disjoint measurable windows, with no
positivity assumptions on the rate or the window probabilities. -/
theorem poissonizedCountLaw_disjoint_windows {E : Type*} [MeasurableSpace E] {d : ℕ}
    (r : ℝ≥0) (P : ProbabilityMeasure E) (B : Fin d → Set E)
    (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (fun i j => Disjoint (B i) (B j))) :
    (poissonizedCountLaw r P (windowIndicatorVector B) : Measure (Fin d → ℕ)) =
      productPoissonMeasure (fun i => r * P (B i)) := by
  apply measure_eq_of_countCharacter_integrals
  intro t
  rw [poissonizedCountLaw_integral_character r P _ (windowIndicatorVector_measurable B hB)
    (countCharacter t) (countCharacter_zero t) (countCharacter_add t)
    (fun z => (countCharacter_norm t z).le),
    integral_countCharacter_windowIndicator P B hB hdisj t,
    productPoissonMeasure_integral_countCharacter, ← Complex.exp_sum]
  congr 1
  rw [add_sub_cancel_left, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

end WP.Probability

