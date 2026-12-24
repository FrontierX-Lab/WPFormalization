import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCapScale

/-! Recover a cap volume difference from the limit of angular integrals on shrinking rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows MeasureTheory WP.External Weak

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

theorem level_cap_tail (b ε : ℝ) (l : b₀) :
    (∀ δ, Integrable fun y => K.radialTail δ (i₀ l) y * K.levelCapFactor b ε ε l y) ∧
    Tendsto (fun δ => ∫ y, K.radialTail δ (i₀ l) y * K.levelCapFactor b ε ε l y)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hi := (K.level_cap_factors b ε ε).1 l
  have hm (δ : ℝ) : AEStronglyMeasurable
      (fun y => K.radialTail δ (i₀ l) y * K.levelCapFactor b ε ε l y) volume :=
    (K.radial_tail_meas δ _).aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hb (δ : ℝ) : ∀ᵐ y, ‖K.radialTail δ (i₀ l) y * K.levelCapFactor b ε ε l y‖ ≤
      ‖K.levelCapFactor b ε ε l y‖ := by
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (K.radial_tail_le δ _ y)
  refine ⟨fun δ => hi.norm.mono' (hm δ) (hb δ), ?_⟩
  suffices Tendsto (fun δ => ∫ y, K.radialTail δ (i₀ l) y * K.levelCapFactor b ε ε l y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : V, (0 : ℝ))) by simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖K.levelCapFactor b ε ε l y‖)
    (Eventually.of_forall hm) (Eventually.of_forall hb) hi.norm ?_
  filter_upwards [section_nonzero_ae hr t (i₀ l)] with y hy
  apply tendsto_const_nhds.congr'
  by_cases h : y ∈ (Y₀).chart (i₀ l)
  · have hp := (exceptionWeight (baseCover hr) (cover hr) (markedProjection hr) t).positive_sq
      (sectionAt hr t) h (hy h)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)]
      with δ he hd
    change 0 < δ at he
    rw [radialTail, Set.indicator_of_mem h, K.radial_above he ((half_lt_self he).trans hd).le,
      sub_self, zero_mul]
  filter_upwards with δ
  rw [radialTail, Set.indicator_of_notMem h, zero_mul]

theorem level_cap_read (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l, Integrable (K.levelCapFlux b ε δ l)) ∧
    Tendsto (fun δ => ∑ l, ∫ y, K.levelCapFlux b ε δ l y) (𝓝[>] (0 : ℝ))
      (𝓝 (capVolume hr t 0 0 - capVolume hr t 0 b)) := by
  have ht := tendsto_finsetSum Finset.univ fun l _ => (K.level_cap_tail b ε l).2
  have hu := ht.sub_const (capVolume hr t 0 b - capVolume hr t 0 0)
  simp only [Finset.sum_const_zero, zero_sub, neg_sub] at hu
  have hw : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ 2 * δ ≤ ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos he))]
      with δ hd hδ
    change δ < ε / 2 at hδ
    exact ⟨hd, by linarith⟩
  constructor
  · filter_upwards [hw] with δ hd l
    exact (((K.level_cap_tail b ε l).1 δ).sub ((K.level_cap_factors b ε δ).1 l)).congr
      (K.level_cap_flux_ae b hd.1 hd.2 l).symm
  apply hu.congr'
  filter_upwards [hw] with δ hd
  rw [← K.level_cap_mass b ε δ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_congr_ae (K.level_cap_flux_ae b hd.1 hd.2 l)]
  exact (integral_sub ((K.level_cap_tail b ε l).1 δ) ((K.level_cap_factors b ε δ).1 l)).symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
