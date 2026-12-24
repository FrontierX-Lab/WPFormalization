import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistPatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDominated
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistReadingLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeActual

/-! A uniform integrable majorant and vanishing of the actual iterated band limit. -/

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

theorem waist_global_domination (hK : ActualReflection hr₁ K.J)
    (hN : GoodPotential hr₁ K.N) (ε : ℝ) (l : b₀) :
    ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ interior hr (i₀ l), ∀ s : ℝ, 0 < s → s < δ → ‖K.bandDefect ε s l y‖ ≤ b y := by
  have h (x : V) (hx : x ∈ K.compactCore l) :
      ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
        ∀ᶠ y in 𝓝 x, y ∈ interior hr (i₀ l) →
          ∀ s : ℝ, 0 < s → s < δ → ‖K.bandDefect ε s l y‖ ≤ b y := by
    by_cases hz : (sectionAt hr t).coord (i₀ l) x = 0
    · exact K.waist_band_domination hK hN ε l (((V₀).piece l).inside hx.1) hz
    obtain ⟨δ,hd,hh⟩ := K.band_defect_away ε l hx hz
    refine ⟨δ,fun _ => 0,hd,integrable_zero _ _ _,fun _ => le_rfl,?_⟩
    filter_upwards [hh] with y hy hi s hs hδ
    rw [hy hi s hs hδ,norm_zero]
  exact K.waist_patch_domination ε l h

theorem waist_band_vanishes (hK : ActualReflection hr₁ K.J)
    (hN : GoodPotential hr₁ K.N) (H : Height hr₁) (hb : K.HeightBound H) (ε : ℝ) :
    Tendsto (K.bandReading H ε) (𝓝[>] 0) (𝓝 0) :=
  K.waist_reading_limit H hN hb ε (K.waist_global_domination hK hN ε)

theorem waist_cap_square (hK : ActualReflection hr₁ K.J)
    (hN : GoodPotential hr₁ K.N) (hc : K.commonSweeps) (ε : ℝ) :
    volumeCoeff hr t a 1 = K.capSquareIntegral ε := by
  obtain ⟨H,hb⟩ := K.height_bound_exists hN
  have h := tendsto_nhds_unique (K.band_reading H hN hb hc ε)
    (K.waist_band_vanishes hK hN H hb ε)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
