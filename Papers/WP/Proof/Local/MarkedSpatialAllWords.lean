import Papers.WP.Proof.Local.MarkedSpatialPositive
import Papers.WP.Proof.Local.MarkedSpatialSupport

/-! Unconditional Gaussian replacement for all the actual ranked
angular path families in the original fixed-leaf child. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

theorem weightedDiff_norm (b : Word → J → ℝ) (p : Word → J → List ℕ) (z : Word → ℂ)
    (hz : ∀ w, ‖z w‖ ≤ 1) (t : FiniteTree) : ‖weightedDiff b p z t‖ ≤ 2 := by
  let w := ordinaryMarkedWordReadout t
  change ‖z w * phaseDiff (b w) (p w) t‖ ≤ _
  rw [norm_mul,phaseDiff]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hz w)).trans
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (sharedKernel_nonneg (b w) (p w)) (by norm_num : (0:ℝ) ≤ 2)))
  simpa [one_add_one_eq_two] using add_le_add (le_refl (1:ℝ)) hh

theorem original_all_words (L : ℝ)
    (b : ℕ → Word → J → ℝ) (p : ℕ → Word → J → List ℕ) (z : ℕ → Word → ℂ)
    (hz : ∀ N w, ‖z N w‖ ≤ 1)
    (hb : ∀ᶠ N in atTop, ∀ w, normSum (b N w) ≤ L / (N : ℝ) ^ ((1 : ℝ) / 4))
    (hp : ∀ N (s : MarkedSpatialShape),
      originalOrdinaryMarkedWordLaw {s.code} ≠ 0 → ∀ j, p N s.code j ∈ s.cylinder.rankPaths) :
    Tendsto (fun N => ∫ t, weightedDiff (b N) (p N) (z N) t ∂ChildLaw.conditionedChild N)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK,hE⟩ := usable_prob (ε / 4) (by positivity)
  let D := rankCeiling K
  let A (N : ℕ) := usable N K (D N)
  have ht := original_projection_average K L hK.le D
    (Eventually.of_forall (rankCeiling_le hK.le)) A b p z (by
      filter_upwards [hb] with N hN
      rintro w ⟨s,rfl,hs,he,hd⟩
      have h := hp N s hs
      exact ⟨s,rfl,hs,he,hz N s.code,hN s.code,h,fun j => hd _ (h j)⟩)
  filter_upwards [hE,eventually_gt_atTop 0,
    (Metric.tendsto_nhds.mp ht) (ε / 2) (by positivity)] with N he hn hmain
  let := ChildLaw.conditionedChild_probability N hn
  let F := weightedDiff (b N) (p N) (z N)
  let G := ordinaryMarkedWordReadout ⁻¹' A N
  have hm : MeasurableSet G :=
    measurable_ordinaryMarkedWordReadout (Set.to_countable _).measurableSet
  have hu : ∀ t, ‖F t‖ ≤ 2 := weightedDiff_norm _ _ _ (hz N)
  have hi : Integrable F (ChildLaw.conditionedChild N) := Integrable.of_bound
    (measurable_weightedDiff _ _ _).aestronglyMeasurable 2 (ae_of_all _ hu)
  have hc : ‖∫ t in Gᶜ, F t ∂ChildLaw.conditionedChild N‖ ≤
      2 * (ChildLaw.conditionedChild N).real Gᶜ :=
    norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _) (ae_of_all _ hu)
  rw [dist_zero_right] at hmain ⊢
  rw [← integral_add_compl hm hi]
  refine (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hmain hc).trans_le ?_)
  have hh : (ChildLaw.conditionedChild N).real Gᶜ ≤ ε / 4 := he
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
