import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyExchangeSample
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeightedSquare

/-! The product of all zero-order profiles tends to one in the actual volume integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary
open WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Surface Forget.Fibre Forget.Fibre.System Relative
attribute [local instance] finiteType
open Sparse

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "I₁" => Index (families hr₁)
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁

variable {ι : Type*} [Fintype ι] (u : ι → Fin n) (L : ∀ j, MeasuredCut hr (u j) a)
    (τ : ι → Equiv.Perm (Fin (n + 1)))
    (hK : ActualReflection (stable_succ hr) K.J)
    (hL : ∀ j, ActualReflection (stable_succ hr) (L j).J)

local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

theorem many_end (E : (Y₀).closedForms 2) (F : ℝ → ℝ)
    (hF : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hu : 3 * s ≤ a / 4),
      F s = K.manySample E (K.manyWeight u L τ hK hL (fun _ => 0) hs hu)) :
    Tendsto F (𝓝[>] 0) (𝓝 (∑ l : b₀, ∫ y, ((V₀).normalized S₀ l).realWeight y *
      liouville (K.N.metrics.curvature 0 (i₀ l) y + E.val.val (i₀ l) y))) := by
  let Q := fun (l : b₀) (y : V) =>
    liouville (K.N.metrics.curvature 0 (i₀ l) y + E.val.val (i₀ l) y)
  let U := fun (s : ℝ) (l : b₀) (y : V) =>
    ∏ j, rise s (K.otherMoment (τ j) (u j) (i₀ l) y)
  let D := fun (s : ℝ) (l : b₀) (y : V) => ((V₀).normalized S₀ l).realWeight y * (U s l y * Q l y)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ 3 * s ≤ a / 4 := by
    have ha := K.positive
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < a / 12 by positivity))] with s hs hs'
    exact ⟨hs, by change s < a / 12 at hs'; linarith⟩
  have he (s : ℝ) (hs : 0 < s) (hu : 3 * s ≤ a / 4) (l : b₀) :
      D s l = fun y => ((V₀).normalized S₀ l).realWeight y *
        ((K.manyWeight u L τ hK hL (fun _ => 0) hs hu).value (i₀ l) y * Q l y) := by
    funext y
    simp only [D,U,many_value,iteratedDeriv_zero]
  have hbound (s : ℝ) (l : b₀) (y : V) :
      ‖D s l y‖ ≤ ‖((V₀).normalized S₀ l).realWeight y * Q l y‖ := by
    have hu : ‖U s l y‖ ≤ 1 := by
      rw [show U s l y = ∏ j, rise s (K.otherMoment (τ j) (u j) (i₀ l) y) from rfl,norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [rise,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    dsimp only [D]
    rw [mul_left_comm,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hu
  refine Tendsto.congr' (f₁ := fun s => ∑ l : b₀, ∫ y, D s l y) ?_ ?_
  · filter_upwards [hsmall,hF] with s hs hf
    rw [hf hs.1 hs.2,manySample,coveredMass]
    exact Finset.sum_congr rfl fun l _ => by rw [he s hs.1 hs.2]
  refine tendsto_finsetSum Finset.univ fun l _ => ?_
  have hi : Integrable (fun y => ((V₀).normalized S₀ l).realWeight y * Q l y) :=
    K.fixed_sample_integrable E.val.val (fun i => (E.val.property.1 i).continuousOn) l
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖((V₀).normalized S₀ l).realWeight y * Q l y‖)
    ?_ (Eventually.of_forall fun s => Eventually.of_forall (hbound s l)) hi.norm ?_
  · filter_upwards [hsmall] with s hs
    rw [he s hs.1 hs.2]
    exact (K.many_sample_integrable E
      (K.manyWeight u L τ hK hL (fun _ => 0) hs.1 hs.2) l).aestronglyMeasurable
  filter_upwards [small_full hr l] with y hy
  apply tendsto_const_nhds.congr'
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · filter_upwards with s
    simp only [D,hw,zero_mul]
  have hall : ∀ j, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      rise s (K.otherMoment (τ j) (u j) (i₀ l) y) = 1 := by
    intro j
    have hp := K.other_positive (L j) hK (hL j) (τ j) _ (hy hw)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hp))] with s hs hs'
    change s < K.otherMoment (τ j) (u j) (i₀ l) y / 2 at hs'
    exact rise_right hs (by linarith)
  filter_upwards [eventually_all.mpr hall] with s hs
  have hu : U s l y = 1 := Finset.prod_eq_one fun j _ => hs j
  simp only [D,hu,one_mul,Q]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
