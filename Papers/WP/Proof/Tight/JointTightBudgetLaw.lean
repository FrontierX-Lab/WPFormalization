import Papers.WP.Proof.Tight.JointTightBudgetCount
import Papers.WP.Proof.Tight.JointTightEventLaw

/-! The larger deterministic length budget costs only five fixed separating
moments, each negligible at arbitrary cusp density. No constants in the
marked observable, limiting process, or probability measures are changed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped _root_.Topology ENNReal NNReal _root_.Classical
namespace WP.V5.GenuineChildCut.TightBudgetLaw
open External Set MeasureTheory Filter
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.TightMoments WP.Tight WP.Tight.SpectrumTupleExtensions
open TightGeometry TightTopology TightBudget TightExtension
open TightBad TightConnected TightBudgetCount

local notation "I₀" => jointGeometry.toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison (I₀) (h₀)
local notation "Z₀" g:max n:max => TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0)
local notation "μ₀" => connectedCuspProbability jointGeometry

variable (MI : BuddLionsTightIntegration jointGeometry jointTightRegions (H₀) geodesics topology)
    (htie : ∀ g n, 2 ≤ g → ∀ᵐ X ∂(μ₀) g n, geodesics.NoSimpleLengthTies (X := X))
    (ha : ∀ {g n : ℕ} (X : Z₀ g n), Arc X)
    (hn : ∀ {g n : ℕ} (X : Z₀ g n), Self X)
include MI htie ha hn

set_option maxHeartbeats 1000000 in
-- Finite sums and the actual geometric predicates must use the identical cusp realization.
theorem integral {g n r : ℕ} (hg : 2 ≤ g) (ε a B : ℝ)
    (he : 0 < ε) (hea : ε < a) (haB : a ≤ B) :
    (∫⁻ X, (scaledMarkedBadCount geodesics g r n a B X : ℝ≥0∞) ∂(μ₀) g n) ≤
      (∫⁻ X, (scaledShortAugmentedCount geodesics g r n (fun _ => a) (fun _ => B) ε X :
        ℝ≥0∞) ∂(μ₀) g n) +
      ∑ m : Fin 5, ∫⁻ X, (TightSeparating.tightSeparatingCount geodesics topology (r + m.val)
        (window B ε / tightScale ((n : ℝ) / g)) X : ℝ≥0∞) ∂(μ₀) g n := by
  let μ := (μ₀) g n
  let S : Z₀ g n → ℝ≥0∞ := fun X =>
    scaledShortAugmentedCount geodesics g r n (fun _ => a) (fun _ => B) ε X
  let F (m : Fin 5) : Z₀ g n → ℝ≥0∞ := fun X =>
    TightSeparating.tightSeparatingCount geodesics topology (r + m.val)
      (window B ε / tightScale ((n : ℝ) / g)) X
  have hmF (m : Fin 5) : Measurable (F m) := by
    simpa only [F,ENNReal.ofReal_natCast] using
      (TightSeparating.tightSeparatingCount_measurable topology MI g (r + m.val) n
        (by unfold Stable;omega) (window B ε / tightScale ((n : ℝ) / g))).ennreal_ofReal
  change (∫⁻ X, (scaledMarkedBadCount geodesics g r n a B X : ℝ≥0∞) ∂μ) ≤
    (∫⁻ X, S X ∂μ) + ∑ m : Fin 5, ∫⁻ X, F m X ∂μ
  rw [← lintegral_finsetSum _ (fun m _ => hmF m),
    ← lintegral_add_right _ (Finset.measurable_sum _ (fun m _ => hmF m))]
  apply lintegral_mono_ae
  filter_upwards [htie g n hg] with X ht
  have hb := pointwise (r := r) X (ha X) (hn X) hg ht _ ε a B
    (scaled ((n : ℝ) / g) (by positivity)) he hea haB
  have hmul (u : ℝ) : (tightScale ((n : ℝ) / g))⁻¹ * u = u / tightScale ((n : ℝ) / g) :=
    by ring
  simp only [hmul] at hb
  dsimp only [scaledMarkedBadCount,S,F,scaledShortAugmentedCount,
    TightSeparating.tightSeparatingCount]
  exact_mod_cast hb

theorem estimate : TightEventLaw.Estimate geodesics := by
  intro r gs ns hgs a B hlo haB
  let _ : IsLocallyFiniteMeasure tightIntensity :=
    IsLocallyFiniteMeasure.withDensity_ofReal TightConnected.tightIntensityDensity_continuous
  have hK : tightIntensity (Icc a B) ^ r ≠ ∞ :=
    ENNReal.pow_ne_top isCompact_Icc.measure_lt_top.ne
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases hζtop : ζ = ∞
  · simp only [hζtop,le_top,eventually_const]
  have hζp : 0 < ζ.toReal := ENNReal.toReal_pos hζ.ne' hζtop
  have hhalf := half_pos hζp
  obtain ⟨ε,he,hea,hsmall⟩ := tight_intensity_small_window_mul_below a hlo
    (tightIntensity (Icc a B) ^ r) hK (ENNReal.ofReal (ζ.toReal / 2))
      (ENNReal.ofReal_pos.mpr hhalf)
  have htshort := augmentedConst jointTightRegions TightBad.actual geodesics topology MI
    r gs ns hgs a B ε hlo.le (hlo.trans_le haB).le
  have htsep := TightBad.shifted jointTightRegions geodesics topology TightBad.actual MI
    r 5 gs ns hgs (window B ε) (TightBudget.positive (hlo.trans_le haB) he).le
  filter_upwards [hgs.eventually_ge_atTop 2,htshort.eventually (gt_mem_nhds hsmall),
    htsep.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf))] with j hj hjshort hjsep
  have hb := integral MI htie ha hn (g := gs j) (n := ns j) (r := r) hj ε a B he hea haB
  apply hb.trans ((add_le_add hjshort.le hjsep.le).trans_eq ?_)
  rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves, ENNReal.ofReal_toReal hζtop]

end WP.V5.GenuineChildCut.TightBudgetLaw
end
