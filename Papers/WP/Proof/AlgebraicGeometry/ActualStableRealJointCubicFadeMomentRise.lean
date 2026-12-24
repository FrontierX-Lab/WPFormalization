import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeMomentLimit

/-! Evaluate the height limits for the rise and the differentiated rise profiles. -/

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


local notation "W₂" => heightWeight (hr := hr)

variable (H : Height (stable_succ hr)) (hN : GoodPotential (stable_succ hr) K.N)
    (hb : K.HeightBound H)

include hN hb in
theorem height_cap_rise {k : ℕ} (hk : k < d₀) (ε : ℝ) {s : ℝ} (hs : 0 < s)
    (hu : 2 * s ≤ a / 4) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.heightCapFlux k ε (rise s) l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.heightCapFlux k ε (rise s) l y)
      atTop (𝓝 (∑ l, ∫ y, rise s (K.moment (i₀ l) y) * K.heightCapCoeff k ε l y)) := by
  refine K.height_cap_limit H hN hb hk ε (rise_smooth s) hs (fun _ => rise_left hs)
    (C := 1) ?_ (fun _ h => rise_right hs (hu.trans h))
  intro z
  rw [rise, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

include hN hb in
theorem height_cap_deriv {k : ℕ} (hk : k < d₀) (ε : ℝ) {s : ℝ} (hs : 0 < s)
    (hu : 2 * s ≤ a / 4) :
    (∀ᶠ R in atTop, ∀ l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.heightCapFlux k ε (deriv (rise s)) l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y * K.heightCapFlux k ε (deriv (rise s)) l y)
      atTop (𝓝 (∑ l, ∫ y, deriv (rise s) (K.moment (i₀ l) y) * K.heightCapCoeff k ε l y)) := by
  have hr' : ContDiff ℝ 2 (rise s) :=
    (Real.smoothTransition.contDiff (n := 2)).comp ((contDiff_id.div_const s).sub contDiff_const)
  have hd : ContDiff ℝ 1 (deriv (rise s)) := by
    have hd : ContDiff ℝ 1 (fderiv ℝ (rise s)) := hr'.fderiv_right (by norm_num)
    exact hd.clm_apply (contDiff_const (c := (1 : ℝ)))
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := s) (b := 2 * s)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  refine K.height_cap_limit H hN hb hk ε hd hs (fun _ => rise_first hs)
    (C := |C|) ?_ (fun _ h => rise_last hs (hu.trans h))
  intro z
  rcases le_or_gt z s with h|h
  · rw [rise_first hs h, norm_zero]
    exact abs_nonneg _
  rcases le_or_gt (2 * s) z with h'|h'
  · rw [rise_last hs h', norm_zero]
    exact abs_nonneg _
  exact (hC _ ⟨h.le,h'.le⟩).trans (le_abs_self _)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
