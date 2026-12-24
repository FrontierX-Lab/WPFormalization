import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSampleBand

/-! The transition curvature contributes vanishing L¹ mass on the whole measured space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery


open Set MeasureTheory
variable {κ X : Type} [Fintype κ] [MeasurableSpace X] {ν : Measure X}

def bent (a : κ → ℝ) (δ : ℕ → κ → ℝ) (μ : κ → X → ℝ)
    (w : ℕ → X → ℝ) (Ω : ℕ → X → Alt d 2) (H : ℕ → X → κ → Alt d 2)
    (n : ℕ) (x : X) :=
  mask a (δ n) μ x * probe w Ω H n x (fun i => correction (a i) (δ n i) (μ i x))

theorem band_l1 {δ : ℕ → κ → ℝ} {μ : κ → X → ℝ}
    (hμ : ∀ i, Measurable (μ i)) (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ)))
    (a : κ → ℝ) (ha : ∀ i, 0 < a i)
    (w : ℕ → X → ℝ) (Ω : ℕ → X → Alt d 2) (H : ℕ → X → κ → Alt d 2)
    {b : ℝ} (hb : 0 < b)
    (hi : ∀ c : κ → ℝ, (∀ i, c i ∈ Icc 0 b) → ∃ B : ℝ, ∀ n,
      Integrable (fun x => probe w Ω (band a μ H) n x c) ν ∧
      ∫ x, ‖probe w Ω (band a μ H) n x c‖ ∂ν ≤ B) :
    (∀ᶠ n in atTop, Integrable (bent a δ μ w Ω H n) ν) ∧
    Tendsto (fun n => ∫ x, ‖bent a δ μ w Ω H n x -
      mask a (δ n) μ x * (w n x * liouville (Ω n x))‖ ∂ν) atTop (𝓝 0) := by
  have hpos : ∀ᶠ n in atTop, ∀ i, 0 < δ n i := eventually_all.mpr fun i =>
    (hδ i).eventually self_mem_nhdsWithin
  have hcut : ∀ᶠ n in atTop, ∀ i, δ n i ≤ a i / 2 := eventually_all.mpr fun i =>
    ((hδ i).mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds (half_pos (ha i)))
  let U := fun n => small a (δ n) μ
  let D := fun n x => probe w Ω (band a μ H) n x (U n x) - probe w Ω (band a μ H) n x 0
  have hd : (∀ᶠ n in atTop, Integrable (D n) ν) ∧
      Tendsto (fun n => ∫ x, ‖D n x‖ ∂ν) atTop (𝓝 0) :=
    curvature_l1 hδ U (fun n => small_measurable _ _ hμ)
      (hpos.mono fun n hn => small_bound _ _ _ hn) w Ω _ hb hi
  have hbase (n : ℕ) (x : X) :
      probe w Ω (band a μ H) n x 0 = w n x * liouville (Ω n x) := by simp [probe]
  have he : ∀ᶠ n in atTop, ∀ x, bent a δ μ w Ω H n x -
      mask a (δ n) μ x * (w n x * liouville (Ω n x)) = mask a (δ n) μ x * D n x := by
    filter_upwards [hpos, hcut] with n hn hn' x
    rw [bent, reduce_band a (δ n) μ hn hn', ← hbase, ← mul_sub]
  constructor
  · obtain ⟨_, hz⟩ := hi 0 fun _ => ⟨le_rfl, hb.le⟩
    filter_upwards [he, hd.1] with n hn hn'
    refine ((mask_integrable hμ hn' a (δ n)).add
      (mask_integrable hμ (hz n).1 a (δ n))).congr ?_
    filter_upwards with x
    change mask a (δ n) μ x * D n x + _ = _
    dsimp only
    rw [← hn, hbase, sub_add_cancel]
  obtain ⟨B, _, hB⟩ := mask_bound a μ
  have ht := hd.2.const_mul B
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) _ ht
  filter_upwards [he, hd.1] with n hn hn'
  simp_rw [hn]
  rw [← integral_const_mul]
  refine integral_mono (mask_integrable hμ hn' a (δ n)).norm (hn'.norm.const_mul B) ?_
  intro x
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _)

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
