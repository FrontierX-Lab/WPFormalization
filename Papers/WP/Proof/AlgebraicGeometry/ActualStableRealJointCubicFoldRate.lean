import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstRise

/-! The differentiated kernels leave a full power of the fast scale after projection. -/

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

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

variable (E : FixedClosed hr)

theorem projected_rate (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (ε : ℝ) (l : b₀) (j : ℕ) (hj : j < d₁) (k : ℕ) (hk : k ≤ 1) :
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y ∈ interior hr (i₀ l),
        ‖iteratedDeriv (k + 1) (rise s) (K.moment (i₀ l) y) * K.projectedGap E ε l j y‖ ≤
          s * B y := by
  obtain ⟨δ,B,hδ,hi,hn,hh⟩ := K.projected_gap_bound E hc hK hN ε l j hj
  obtain ⟨A,hA,h⟩ := order_rise_cost (k + 1)
  have hp (y : V) : 0 ≤ 3 * A * B y := mul_nonneg (by positivity) (hn y)
  refine ⟨_,hi.const_mul (3 * A),hp,?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < δ / 3 by positivity))] with s hs hs' y hy
  change 0 < s at hs
  change s < δ / 3 at hs'
  let m := K.moment (i₀ l) y
  by_cases hm : m ∈ Ioo (s / 2) (3 * s)
  · have hm₀ : 0 < m := (half_pos hs).trans hm.1
    have hm₁ : m ≤ 1 := (pairMoment_bounds 0 t.succ (K.projection (i₀ l) y)).2
    have ht := hh y hy hm₀ (hm.2.trans (by linarith))
    let v := ‖iteratedDeriv (k + 1) (rise s) m‖
    have hv : v * m ^ 2 ≤ A :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm₀.le hm₁ (by omega))
        (norm_nonneg _)).trans (h s m hs hm)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
    calc
      _ = (v * m ^ 2) * m * B y := by unfold v m; ring
      _ ≤ A * (3 * s) * B y := mul_le_mul_of_nonneg_right
        (mul_le_mul hv hm.2.le hm₀.le hA) (hn y)
      _ = _ := by ring
  rw [order_rise_off hs hm k,zero_mul,norm_zero]
  exact mul_nonneg hs.le (hp y)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
