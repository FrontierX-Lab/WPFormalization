import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistCompact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldNodalBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinBand

/-! Pass from the compact core to the whole smooth domain of each weighted chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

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
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)





theorem waist_patch_domination (ε : ℝ) (l : b₀)
    (h : ∀ x ∈ K.compactCore l, ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧
      (∀ y, 0 ≤ b y) ∧ ∀ᶠ y in 𝓝 x, y ∈ interior hr (i₀ l) →
        ∀ s : ℝ, 0 < s → s < δ → ‖K.bandDefect ε s l y‖ ≤ b y) :
    ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ interior hr (i₀ l), ∀ s : ℝ, 0 < s → s < δ → ‖K.bandDefect ε s l y‖ ≤ b y := by
  obtain ⟨b,hi,hb,hh⟩ := K.waist_uniform_core ε l h
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh.and K.band_defect_core)
  refine ⟨δ,b,hδ,hi,hb,fun y hy s hs hs' => ?_⟩
  by_cases hzero : K.bandDefect ε s l y = 0
  · rw [hzero,norm_zero]
    exact hb y
  have hw : ((V₀).normalized S₀ l).realWeight y ≠ 0 := by
    intro hw
    apply hzero
    rw [K.spin_decomposition ε s l y 0]
    exact mul_eq_zero_of_left hw _
  obtain ⟨hp,hq⟩ := he (show s ∈ Set.Ioo (0 : ℝ) δ from ⟨hs,hs'⟩)
  exact hp y (hq l y (((V₀).normalized S₀ l).supportReal hw) hy ε hzero) hy


end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
