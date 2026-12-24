import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighTailControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighTailSum
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityFluxWeight

/-! Separate the weighted first-order density from its integrable transverse derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

attribute [local instance] finiteType
open Sparse Sparse.Cubic.JointCap Physical.Weak Forget.Descent WP.External.TopPairing
variable {g n : ℕ} {hr : 2 < 2 * g + n} {t u : Fin n} {a b : ℝ}
local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₂" => WP.dimension g (n + 2)
local notation "V" => RealModel d₂
local notation "J₂" => Index (families h₂)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "τ" => swapFresh n
local notation "S₀" => arrows h₁
local notation "V₀" => cover h₁
local notation "b₀" => Fin (Exists.choose (finite h₁))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "J₀" => SmoothCurves.rotation d₂
variable (K : MeasuredCut (stable_succ hr) t.succ a) (L : MeasuredCut (stable_succ hr) u.succ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y
variable {i j : Index (families (stable_succ (stable_succ hr)))}
    {x : RealModel (WP.dimension g (n + 2))}

local notation "W₂" => heightWeight (hr := h₁)

theorem high_fixed_products (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J)
    (E : FixedClosed h₁) (hE : E.ChartBounded)
    (H : Height h₂) (hb : K.HeightBound H) (p q : ℕ) (hd : q < d₂) (ε : ℝ)
    {s : ℝ} (hs : 0 < s) (hu : 3 * s ≤ b / 4) (hv : 3 * s ^ 2 ≤ a / 4) :
    let W := K.fixedOtherRise L hK hL τ hs hu
    ∀ᶠ R in atTop, ∀ l,
      (Integrable fun y => (W₂) H R (i₀ l) y *
        (W.value (i₀ l) y * K.highFixedTerm E p q ε (s ^ 2) l y)) ∧
      (Integrable fun y => (W₂) H R (i₀ l) y * K.highFixedBend E W p q ε (s ^ 2) l y) := by
  intro W
  have h := K.high_weight_limit E H W hE hN hb p q hd ε (pow_pos hs 2) hv
  have h' := K.high_fixed_limit E H hE hN hb p q hd ε (pow_pos hs 2) hv
  filter_upwards [h.1,h'.1] with R ha ha' l
  have hi : Integrable (fun y => (W₂) H R (i₀ l) y *
      (W.value (i₀ l) y * K.highFixedTerm E p q ε (s ^ 2) l y)) := by
    have hz (y : V) (hw : ((V₀).normalized S₀ l).realWeight y = 0) :
        (W₂) H R (i₀ l) y * K.highFixedTerm E p q ε (s ^ 2) l y = 0 := by
      simp only [highFixedTerm,fixedPowerTerm,fixedPowerFlux,fixedPowerCoeff,hw,
        zero_mul,mul_zero,sub_zero,Finset.sum_const_zero]
    exact (W.integrable_mul l (ha' l) hz).congr
      (Eventually.of_forall fun _ => mul_left_comm _ _ _)
  refine ⟨hi,((ha l).sub hi).congr ?_⟩
  filter_upwards with y
  rw [Pi.sub_apply,mul_add,add_sub_cancel_left]

set_option maxHeartbeats 1600000 in
-- Combine both weighted Stokes limits at each scale after justifying the split of the integral.
theorem high_other_rate (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (E : FixedClosed h₁) (hE : E.ChartBounded)
    (H : Height h₂) (hb : K.HeightBound H) (p q : ℕ) (hd : q < d₂) (ε : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hu : 3 * s ≤ b / 4),
      let W := K.fixedOtherRise L hK hL τ hs hu
      ∀ᶠ R in atTop, ‖∑ l, ∫ y, (W₂) H R (i₀ l) y *
        (W.value (i₀ l) y * K.highFixedTerm E p q ε (s ^ 2) l y)‖ ≤ s * C := by
  obtain ⟨C,hC⟩ := K.high_bend_control (hr := hr) L hK hN hL hM E hE H p q ε
  have ha := K.positive
  refine ⟨1 + C,?_⟩
  filter_upwards [hC,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < min 1 (a / 12) by positivity))] with s h hs' hs hu W
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs'
  have hv : 3 * s ^ 2 ≤ a / 4 := by nlinarith
  have hp := K.high_fixed_products (hr := hr) L hK hN hL E hE H hb p q hd ε hs hu hv
  have ht := K.high_weight_limit E H W hE hN hb p q hd ε (pow_pos hs 2) hv
  filter_upwards [hp,ht.2.eventually (Metric.ball_mem_nhds _ hs)] with R hi hlim
  let f (l : b₀) (y : V) := (W₂) H R (i₀ l) y *
    (W.value (i₀ l) y * K.highFixedTerm E p q ε (s ^ 2) l y)
  let g (l : b₀) (y : V) :=
    (W₂) H R (i₀ l) y * K.highFixedBend E W p q ε (s ^ 2) l y
  have he (l : b₀) (y : V) : (W₂) H R (i₀ l) y * (W.value (i₀ l) y *
      K.highFixedTerm E p q ε (s ^ 2) l y + K.highFixedBend E W p q ε (s ^ 2) l y) =
      f l y + g l y := mul_add _ _ _
  change (∑ l, ∫ y, (W₂) H R (i₀ l) y * (W.value (i₀ l) y *
      K.highFixedTerm E p q ε (s ^ 2) l y + K.highFixedBend E W p q ε (s ^ 2) l y)) ∈
    Metric.ball (0 : ℝ) s at hlim
  have hfg (l : b₀) : (∫ y, f l y + g l y) = (∫ y, f l y) + ∫ y, g l y :=
    integral_add (hi l).1 (hi l).2
  simp_rw [he,hfg,Finset.sum_add_distrib,Metric.mem_ball,dist_zero_right] at hlim
  change ‖∑ l, ∫ y, f l y‖ ≤ _
  rw [← add_sub_cancel_right (∑ l, ∫ y, f l y) (∑ l, ∫ y, g l y),mul_add,mul_one]
  exact (norm_sub_le _ _).trans (add_le_add hlim.le (h hs hu R))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
