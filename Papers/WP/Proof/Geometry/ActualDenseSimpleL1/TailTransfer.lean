import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! An ordinary nonnegative approximation argument on varying probability
spaces. Both first moments and every truncated L1 statement are retained;
no concentration or orbital estimate is supplied as an external field. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory

theorem nonnegative_approximation_l1 {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (mu : ∀ i, Measure (X i)) (F : ∀ i, X i → ℝ) (Z : ℕ → ∀ i, X i → ℝ)
    (c : ℝ) (cs : ℕ → ℝ)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (mu i))
    (hFint : ∀ᶠ i in atTop, Integrable (F i) (mu i))
    (hFmean : Tendsto (fun i => ∫ x, F i x ∂mu i) atTop (𝓝 c))
    (hZint : ∀ m, ∀ᶠ i in atTop, Integrable (Z m i) (mu i))
    (hZle : ∀ m, ∀ᶠ i in atTop, ∀ x, Z m i x ≤ F i x)
    (hZmean : ∀ m, Tendsto (fun i => ∫ x, Z m i x ∂mu i) atTop (𝓝 (cs m)))
    (hZL1 : ∀ m, Tendsto (fun i => ∫ x, |Z m i x - cs m| ∂mu i) atTop (𝓝 0))
    (hcs : Tendsto cs atTop (𝓝 c)) :
    Tendsto (fun i => ∫ x, |F i x-c| ∂mu i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp hcs (eps/4) (by positivity)).exists
  have hmabs : |cs m-c| < eps/4 := by simpa only [Real.dist_eq] using hm
  have htarget : c-cs m+|cs m-c| < eps := by
    have ha := le_abs_self (c-cs m)
    rw [abs_sub_comm] at ha
    linarith
  have hright := ((hFmean.sub (hZmean m)).add (hZL1 m)).add_const |cs m-c|
  simp only [add_zero] at hright
  filter_upwards [hprob,hFint,hZint m,hZle m,
    hright.eventually (eventually_lt_nhds htarget)] with i hp hi hzi hle hr
  let : IsProbabilityMeasure (mu i) := hp
  have hpoint (x : X i) : |F i x-c| ≤
      (F i x-Z m i x)+|Z m i x - cs m|+|cs m-c| := by
    have he : F i x-c = (F i x-Z m i x)+(Z m i x - cs m)+(cs m-c) := by ring
    rw [he]
    calc
      _ ≤ |F i x-Z m i x|+|Z m i x - cs m|+|cs m-c| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = _ := by rw [abs_of_nonneg (sub_nonneg.mpr (hle x))]
  have hIntR : Integrable
      (fun x => (F i x-Z m i x)+|Z m i x - cs m|+|cs m-c|) (mu i) :=
    ((hi.sub hzi).add (hzi.sub (integrable_const _)).abs).add (integrable_const _)
  have hu := integral_mono ((hi.sub (integrable_const _)).abs) hIntR hpoint
  have heR : (∫ x, (F i x-Z m i x)+|Z m i x - cs m|+|cs m-c| ∂mu i) =
      (∫ x, F i x ∂mu i)-(∫ x, Z m i x ∂mu i)+
        (∫ x, |Z m i x - cs m| ∂mu i)+|cs m-c| := by
    have he2 := integral_add ((hi.sub hzi).add
      (hzi.sub (integrable_const (cs m))).abs) (integrable_const |cs m-c|)
    have he1 := integral_add (hi.sub hzi) (hzi.sub (integrable_const (cs m))).abs
    simp only [Pi.add_apply,Pi.sub_apply] at he2 he1
    rw [he2,he1,integral_sub hi hzi]
    simp
  rw [heR] at hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _))]
  exact hu.trans_lt hr

end WP.V5.DenseSimple
