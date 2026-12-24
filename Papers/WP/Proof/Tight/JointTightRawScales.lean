import Papers.WP.Proof.Tight.JointTightRawIntegral

/-! The original two length normalizations for any ordinary WP
observable bounded by the stable labelled-cut integral. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightRawScales

open Set Filter MeasureTheory External TightMoments TightRawIntegral
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightConnected WP.V5.Stage1.ShortTightScales
open scoped _root_.Topology ENNReal

universe w z
variable {H : HyperbolicCurveGeometry.{0, 0, w} jointGeometry}
    (A : MulticurveTopology.{0, 0, w, z} jointGeometry H)
    (k : ℕ) (f : ℕ → ℕ → ℝ → ℝ≥0∞)
    (h : ∀ g ≥ 2, ∀ n L, f g n L ≤ TightRawIntegral.normalized A g n k L)

include h in
lemma dominated (L : ℝ) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ, ∀ d : ℝ, tightScale ((n : ℝ) / (g : ℝ)) ≤ 2 * d →
      f g n (L / d) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, _, N, hN⟩ := uniform_rate A k (2 * L) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop.const_div_atTop C).eventually (gt_mem_nhds hε))
  refine ⟨max 2 (max M N), ?_⟩
  intro g hg n d hd
  have hb : 0 < tightScale ((n : ℝ) / (g : ℝ)) := tightScale_pos _ (by positivity)
  have ha : 0 < d := by linarith
  have hr : L / d ≤ 2 * L / tightScale ((n : ℝ) / (g : ℝ)) := by
    apply (div_le_div_iff₀ ha hb).mpr
    have hm := mul_le_mul_of_nonneg_left hd hL
    nlinarith
  have he : C / (g : ℝ) < ε := hM g (by omega)
  exact (h g (by omega) n _).trans ((TightRawIntegral.mono A g n k hr).trans
    ((hN g (by omega) n).trans (ENNReal.ofReal_le_ofReal he.le)))

include h in
theorem source_scales (L : ℝ) (hL : 0 ≤ L) :
    (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g → ∀ n : ℕ, 2 ≤ n →
      f g n (L / tightParameterScale (inverseY (connectedSaddle g n))) ≤ ENNReal.ofReal ε) ∧
    (∀ n : ℕ, ∀ c : ℝ, 0 < c →
      Tendsto (fun g : ℕ =>
        f g n (L / tightParameterScale (inverseY (c / (2 * (g : ℝ) - 2))))) atTop (𝓝 0)) := by
  constructor
  · intro ε hε
    obtain ⟨S, hS⟩ := saddle_scale_dominates_uniformly
    obtain ⟨N, hN⟩ := dominated A k f h L hL ε hε
    exact ⟨max N S, fun g hg n hn => hN g (by omega) n _ (hS g (by omega) n hn)⟩
  intro n c hc
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases ht : ζ = ∞
  · subst ζ
    exact Eventually.of_forall fun _ => le_top
  obtain ⟨N, hN⟩ := dominated A k f h L hL ζ.toReal (ENNReal.toReal_pos hζ.ne' ht)
  filter_upwards [eventually_ge_atTop N, fixed_reference_scale_dominates n c hc] with g hg hd
  exact (hN g hg n _ hd).trans_eq (ENNReal.ofReal_toReal ht)

end WP.V5.GenuineChildCut.TightRawScales
end
