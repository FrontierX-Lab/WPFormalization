import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSampleSmall

/-! L¹ control with moving curvature allowed and finitely many fixed parameter bounds. -/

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
variable {κ X : Type} [Finite κ] [MeasurableSpace X] {ν : Measure X}

theorem sample_mass {J : Type} [Fintype J] {δ : ℕ → κ → ℝ}
    (hδ : ∀ i, Tendsto (fun n => δ n i) atTop (𝓝[>] (0 : ℝ)))
    (r : J → (κ → ℝ) → ℝ) (hr : ∀ j, Continuous (r j))
    (U : ℕ → X → κ → ℝ) (hu : ∀ n, Measurable (U n))
    (hs : ∀ᶠ n in atTop, ∀ x i, U n x i ∈ Icc 0 (δ n i))
    (f : J → ℕ → X → ℝ)
    (hi : ∀ j, ∃ B : ℝ, ∀ n, Integrable (f j n) ν ∧ ∫ x, ‖f j n x‖ ∂ν ≤ B)
    (D : ℕ → X → ℝ) {b : ℝ} (hb : 0 < b)
    (he : ∀ n x, (∀ i, U n x i ∈ Icc 0 b) →
      D n x = ∑ j, (r j (U n x) - r j 0) * f j n x) :
    (∀ᶠ n in atTop, Integrable (D n) ν) ∧
      Tendsto (fun n => ∫ x, ‖D n x‖ ∂ν) atTop (𝓝 0) := by
  choose B hB using hi
  let C : ℝ := ∑ j, B j
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    le_trans (integral_nonneg fun _ => norm_nonneg _) (hB j 0).2
  let G (n : ℕ) (x : X) := ∑ j, ‖f j n x‖
  have hG (n) : Integrable (G n) ν := integrable_finsetSum _ fun j _ => (hB j n).1.norm
  have hG' (n) : ∫ x, G n x ∂ν ≤ C := by
    unfold G
    rw [integral_finsetSum _ fun j _ => (hB j n).1.norm]
    exact Finset.sum_le_sum fun j _ => (hB j n).2
  have h (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, Integrable (D n) ν ∧
      ∫ x, ‖D n x‖ ∂ν ≤ ε * C := by
    filter_upwards [sample_small hδ r hr hε hb, hs] with n hn hn'
    have hc (x) := hn (U n x) (hn' x)
    have hmeas : AEStronglyMeasurable (D n) ν := by
      rw [funext fun x => he n x (hc x).1]
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        (((hr j).measurable.comp (hu n)).sub measurable_const).aestronglyMeasurable.mul
          (hB j n).1.aestronglyMeasurable
    have hle (x) : ‖D n x‖ ≤ ε * G n x := by
      unfold G
      rw [he n x (hc x).1, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hc x).2 j) (norm_nonneg _)
    have hd := ((hG n).const_mul ε).mono' hmeas (Eventually.of_forall hle)
    refine ⟨hd, (integral_mono hd.norm ((hG n).const_mul ε) hle).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hG' n) hε.le
  refine ⟨(h 1 zero_lt_one).mono fun n hn => hn.1, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · exact fun _ ha => Eventually.of_forall fun _ =>
      ha.trans_le (integral_nonneg fun _ => norm_nonneg _)
  intro ε hε
  have hp : 0 < ε / (C + 1) := by positivity
  filter_upwards [h _ hp] with n hn
  exact hn.2.trans_lt ((mul_lt_mul_of_pos_left (lt_add_one C) hp).trans_eq
    (div_mul_cancel₀ _ (by positivity)))

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
