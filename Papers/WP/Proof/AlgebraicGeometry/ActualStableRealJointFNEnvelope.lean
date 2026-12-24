import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNControlled

/-! The physical measure supplies the integrable envelope for every gauge regularization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

namespace Gauge

variable {hr} (G : Gauge hr)

variable {m : ℕ} (W : (domains hr).FiniteCover m) (L : Fin n → ℝ)

theorem dominates (i : Fin m) (h : G.Controlled L (W.piece i)) :
    ∃ M : ℝ, ∀ j, ∀ᵐ z : V, ‖weightedDensity hr W (regular hr L (G.truncate j)) i z‖ ≤
      M * weighted (comparisons hr) W (derivativeDensity (G.profile W L)) i z := by
  obtain ⟨M,hm⟩ := G.bound L (W.piece i) h
  refine ⟨M,?_⟩
  intro j
  filter_upwards [smooth_full hr (W.piece i)] with z hz
  rw [weighted_eq, weighted]
  let u := W.normalized (comparisons hr) i
  by_cases he : u.realWeight z = 0
  · rw [he,zero_mul,zero_mul,norm_zero,mul_zero]
  have hw : (W.piece i).realWeight z ≠ 0 := by
    intro hw
    apply he
    change (W.piece i).realWeight z / _ = 0
    rw [hw,zero_div]
  have hn : 0 ≤ u.realWeight z := u.nonneg _
  rw [chart_density hr W _ _ _ hw,norm_mul,Real.norm_eq_abs,abs_of_nonneg hn,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (hm j z (hz ((W.piece i).supportReal hw))) hn

theorem smooth_limit (h : ∀ i, G.Controlled L (W.piece i))
    (hi : ∀ i, Integrable (weighted (comparisons hr) W (derivativeDensity (G.profile W L)) i)) :
    SmoothLimit hr W (G.profile W L) L := by
  refine ⟨fun i => G.limit_measurable L _,G.truncate,G.profile_tendsto W L,?_⟩
  intro i
  obtain ⟨M,hM⟩ := G.dominates W L i (h i)
  exact ⟨_,(hi i).const_mul M,hM⟩

end Gauge

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
