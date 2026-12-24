import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldHeight

/-! Remove the second annulus on the actual two-pair space. -/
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


set_option maxHeartbeats 1600000 in
-- The chart permutation and both cross weights occur inside the two limits.
theorem pair_square_limit (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (hd : 1 < d₂) (ε δ : ℝ) :
    Tendsto (L.pairSquare (τ).symm t.succ δ) (𝓝[>] 0)
      (𝓝 (4 * K.fixedSquareMass (onInterior h₁ (movedCap h₁ (τ).symm u.succ δ)) ε)) := by
  let E := onInterior h₁ (movedCap h₁ (τ).symm u.succ δ)
  have hc : ∀ i, ContinuousOn (E.form i) ((Y₂).chart i) := fun i =>
    ((movedCap h₁ (τ).symm u.succ δ).val.property.1 i).continuousOn
  obtain ⟨A,C,h⟩ := K.fold_height (hr := hr) L hK hN hL hM E hc hd ε
  have ha := K.positive
  have hb := L.positive
  have ht : Tendsto (fun s => L.pairSquare (τ).symm t.succ δ s -
      4 * K.weightedSquareMass E τ u.succ ε s) (𝓝[>] 0) (𝓝 0) := by
    have bound : ∀ᶠ s in 𝓝[>] (0:ℝ), ‖L.pairSquare (τ).symm t.succ δ s -
        4 * K.weightedSquareMass E τ u.succ ε s‖ ≤ 2 * (s * A + s ^ 2 * C) := by
      filter_upwards [h,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show 0 < min 1 (min a b / 12) by positivity))] with s h' hs hx
      change 0 < s at hs
      obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx
      have hu : 3*s ≤ b/4 := by linarith [min_le_right a b]
      have hv : 3*s^2 ≤ a/4 := by nlinarith [min_le_left a b]
      have he (x y : ℝ) : 2 * x - 4 * y = 2 * (x - 2 * y) := by ring
      rw [K.square_exchange L τ hK hN hL hM hd δ hs hu hv,he,norm_mul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (h' hs hu hv) (by norm_num)
    refine squeeze_zero_norm' bound ?_
    have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    simpa using ((hz.mul_const A).add ((hz.pow 2).mul_const C)).const_mul 2
  have ht' := ht.add ((K.weighted_square_limit E L hK hL hc τ ε).const_mul 4)
  simpa only [zero_add,sub_add_cancel] using ht'

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
