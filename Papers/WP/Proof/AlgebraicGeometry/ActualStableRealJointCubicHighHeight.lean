import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighWeighted
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeightedSquareStart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighTailProducts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldExchange

/-! Pass to infinite height with a bound uniform in the two cutoffs. -/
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


set_option maxHeartbeats 2400000 in
-- Both height limits expand the finite atlas, its weights and the two moments.
theorem high_height (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (E : FixedClosed h₁) (hc : ∀ i, ContinuousOn (E.form i) ((Y₂).chart i))
    (p q : ℕ) (hd : q < d₂) (ε : ℝ) :
    ∃ A C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (hs : 0 < s) (hu : 3 * s ≤ b / 4)
      (hv : 3 * s ^ 2 ≤ a / 4),
      let W := K.fixedOtherRise L hK hL τ hs hu
      ‖coveredMass h₁ (K.pencilDensity E (K.crossRise (pow_pos hs 2) hv (q + 1)) W (p + 1)) +
        orderWeight q * K.weightedHighMass E p q τ u.succ ε s‖ ≤ s * A + s ^ 2 * C := by
  obtain ⟨H,hb⟩ := K.height_bound_exists hN
  have hE := FixedClosed.chartBounded_of_continuous E hc
  obtain ⟨A,hA⟩ := K.high_other_rate (hr := hr) L hK hN hL hM E hE H hb p q hd ε
  obtain ⟨C,hC⟩ := K.high_norm E p q hc hK hN hd ε H
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_right nhdsWithin_le_nhds).pow 2)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (show (0 : ℝ) < x from hx) _
  refine ⟨A,C,?_⟩
  filter_upwards [hA,hsq.eventually hC] with s h h' hs hu hv W
  have hW (i : J₂) (y : V) : ‖W.value i y‖ ≤ 1 := by
    dsimp only [W]
    rw [K.fixed_other_rise_value L hK hL τ hs hu,Function.comp_apply,rise,
      Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hx := K.pencil_height_limit E (K.crossRise (pow_pos hs 2) hv (q + 1)) W H hc (p + 1)
  have hy := K.weighted_high_height E p q τ u.succ H hc ε s
  apply le_of_tendsto (hx.2.add (hy.2.const_mul (orderWeight q))).norm
  filter_upwards [K.high_fixed_products (hr := hr) L hK hN hL E hE H hb p q hd ε hs hu hv,
    h hs hu] with R hi hf
  let f (l : b₀) (y : V) := (W₂) H R (i₀ l) y *
    (W.value (i₀ l) y * K.highFixedTerm E p q ε (s ^ 2) l y)
  let d (l : b₀) (y : V) := (W₂) H R (i₀ l) y *
    (W.value (i₀ l) y * K.highStart E p q (s ^ 2) l y)
  let z (l : b₀) (y : V) := (W₂) H R (i₀ l) y * K.weightedHighDensity E p q τ u.succ ε s l y
  have he (l : b₀) (y : V) : f l y - (d l y + orderWeight q * z l y) =
      (W₂) H R (i₀ l) y * (W.value (i₀ l) y * K.highError E p q ε (s ^ 2) l y) := by
    dsimp only [f,d,z,W,weightedHighDensity,highError]
    rw [K.fixed_other_rise_value L hK hL τ hs hu,Function.comp_apply]
    ring
  refine (high_mass_gap (orderWeight q) f d z (fun l => (hi l).1) (hx.1 R) (hy.1 R)).trans
    (add_le_add hf ?_)
  simp_rw [he]
  exact h' R W hW

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
