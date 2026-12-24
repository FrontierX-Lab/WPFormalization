import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiScaledAt

/-! Uniform inversion for a compactly supported change of marking. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {H : E → ℂ → ℂ} {μ : E → Coeff} {r : ℝ}

open scoped NNReal

theorem perturbation {φ : ℂ → ℂ} (hs : HasCompactSupport φ) (hc : ContDiff ℝ 1 φ) :
    ∃ e : ℂ → ℂ ≃ₜ ℂ, ∀ᶠ t in 𝓝 (0 : ℂ),
      (∀ z, e t z = z + t * φ z) ∧ AntilipschitzWith 2 (e t) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc (by simp)
  let k : ℝ≥0 := 1 / 2
  have hk : k < 1 := by norm_num [k]
  have hc : Continuous (fun t : ℂ => (C : ℝ) * ‖t‖) := continuous_const.mul continuous_norm
  have hu : ∀ᶠ t in 𝓝 (0 : ℂ),
      ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = z + t * φ z) ∧ AntilipschitzWith 2 e := by
    filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (show (C : ℝ) * ‖(0 : ℂ)‖ < (k : ℝ) by norm_num [k]))] with t ht
    let g := fun z => t * φ z
    let f := fun z => z + g z
    have hg : LipschitzWith k g := LipschitzWith.of_dist_le_mul fun x y => by
      change dist (t * φ x) (t * φ y) ≤ (k : ℝ) * dist x y
      rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hC.dist_le_mul x y) (norm_nonneg _)).trans
        (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right ht.le dist_nonneg)
    have hAnti : AntilipschitzWith 2 f := AntilipschitzWith.of_le_mul_dist fun x y => by
      have he : x - y = (f x - f y) + (g y - g x) := by dsimp [f]; abel
      have ht : dist x y ≤ dist (f x) (f y) + dist (g x) (g y) := by
        rw [dist_eq_norm, he, dist_eq_norm, dist_comm (g x), dist_eq_norm]
        exact norm_add_le _ _
      have hb := hg.dist_le_mul x y
      norm_num [k] at hb ⊢
      linarith
    have hSurj : Function.Surjective f := by
      intro y
      let T (x : ℂ) := y - g x
      have hT : ContractingWith k T := ⟨hk, LipschitzWith.of_dist_le_mul fun x z => by
        have he : T x - T z = g z - g x := by dsimp [T]; abel
        simpa only [dist_eq_norm, he, norm_sub_rev (g z) (g x)] using hg.dist_le_mul x z⟩
      let x := ContractingWith.fixedPoint T hT
      have hx : y - g x = x := hT.fixedPoint_isFixedPt
      exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩
    let e := (hAnti.isEmbedding (continuous_id.add hg.continuous)).toHomeomorphOfSurjective hSurj
    exact ⟨e, fun _ => rfl, hAnti⟩
  classical
  refine ⟨fun t => if h : ∃ e : ℂ ≃ₜ ℂ, (∀ z, e z = z + t * φ z) ∧
    AntilipschitzWith 2 e then h.choose else Homeomorph.refl ℂ, ?_⟩
  filter_upwards [hu] with t ht
  rw [dite_eq_left ht]
  exact ht.choose_spec

omit [NormedSpace ℝ E] in
theorem inverse_near {φ : ℂ → ℂ} {e : E → ℂ ≃ₜ ℂ} {t : E → ℂ}
    (ht : ContinuousAt t x)
    (he : ∀ᶠ y in 𝓝 x, (∀ z, e y z = z + t y * φ z) ∧ AntilipschitzWith 2 (e y))
    (w : ℂ) : ContinuousAt (fun v : E × ℂ => (e v.1).symm v.2) (x, w) := by
  let b := (e x).symm w
  have hc : ContinuousAt (fun v : E × ℂ => 2 * dist v.2 (b + t v.1 * φ b)) (x, w) :=
    continuousAt_const.mul (continuousAt_snd.dist
      (continuousAt_const.add ((ht.comp continuousAt_fst).mul continuousAt_const)))
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hk : Tendsto (fun v : E × ℂ => 2 * dist v.2 (b + t v.1 * φ b)) (𝓝 (x, w)) (𝓝 0) := by
    simpa only [← he.self_of_nhds.1 b, b, Homeomorph.apply_symm_apply, dist_self, mul_zero]
      using hc.tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hk
  filter_upwards [continuousAt_fst.eventually he] with v hv
  have hb := hv.2.le_mul_dist ((e v.1).symm v.2) b
  rw [Homeomorph.apply_symm_apply, hv.1 b, NNReal.coe_ofNat] at hb
  exact hb

end WP.Analysis.PlanarRegularity.Beltrami
