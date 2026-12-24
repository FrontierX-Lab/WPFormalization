import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityBand

/-! Remove the first annulus in a pair, including the entire weighted and transverse error. -/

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

variable {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (τ : Equiv.Perm (Fin (n + 1)))

def pairSquare (u : Fin n) (ε s : ℝ) :=
  -2 * ∑ l, ∫ y, iteratedDeriv 2 (rise (s ^ 2)) (K.otherMoment τ u (i₀ l) y) *
    (rise s (K.moment (i₀ l) y) * K.capSquareDensity ε l y)

def pairBase (u : Fin n) (s : ℝ) :=
  ∑ l, ∫ y, iteratedDeriv 2 (rise (s ^ 2)) (K.otherMoment τ u (i₀ l) y) *
    K.baseDensity (iteratedDeriv 2 (rise s)) l y

theorem pair_first_rate (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (hd : 1 < d₁) (ε : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖K.pairSquare τ u ε s - K.pairBase τ u s‖ ≤ s * C := by
  obtain ⟨H,hb⟩ := K.height_bound_exists hN
  obtain ⟨B,hB⟩ := K.pair_bend_control L τ hK hN hL hM H hd ε
  obtain ⟨A,hA⟩ := K.weighted_band_bound hK hN H hd ε τ u
  have ha := K.positive
  have hc := L.positive
  refine ⟨A+B,?_⟩
  filter_upwards [hB,hA,self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < min 1 (min a b / 12) by positivity))] with s h₁ h₂ hs hx
  change 0 < s at hs
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx
  have hu : 3*s ≤ a/4 := by linarith [min_le_left a b]
  have hv : 3*s^2 ≤ b/4 := by nlinarith [min_le_right a b]
  let G := K.secondRise L hK hL τ (pow_pos hs 2) hv
  apply le_of_tendsto (K.joint_flux_limit G H hN hb hd ε hs hu).norm
  filter_upwards with R
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h₂ G (fun _ => rfl) R) (h₁ hs hv R))

theorem pair_first_limit (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ActualReflection hr₁ L.J) (hM : GoodPotential hr₁ L.N)
    (hd : 1 < d₁) (ε : ℝ) :
    Tendsto (fun s => K.pairSquare τ u ε s - K.pairBase τ u s) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := K.pair_first_rate L τ hK hN hL hM hd ε
  refine squeeze_zero_norm' hC ?_
  simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
    tendsto_id.mono_right nhdsWithin_le_nhds).mul_const C)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
