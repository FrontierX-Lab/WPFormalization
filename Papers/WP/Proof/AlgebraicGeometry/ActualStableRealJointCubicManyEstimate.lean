import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyRead

/-! Control the two boundary moments by the complete interior error. -/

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

local notation "W₂" => heightWeight (hr := hr)
variable (E : FixedClosed hr) (G : CrossWeight hr)

theorem many_estimate (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hN : GoodPotential hr₁ K.N) (q : ℕ) (hd : q < d₁) (ε : ℝ) {s : ℝ}
    (hs : 0 < s) (hu : 3 * s ≤ a / 4) (B : b₀ → V → ℝ)
    (hi : ∀ l, Integrable (B l)) (hn : ∀ l y, 0 ≤ B l y)
    (hb : ∀ l, ∀ y ∈ interior hr (i₀ l),
      ‖∑ j ∈ Finset.range (q + 1), K.manyResidual E G ε q s l j y‖ ≤ s * B l y) :
    ‖K.manyMass E G ε 0 (q+1) s + orderWeight q * K.manyMass E G ε (q+1) 0 s‖ ≤
      s * ∑ l, ∫ y, B l y := by
  obtain ⟨H,hH⟩ := K.height_bound_exists hN
  have ht := K.many_total_limit E H G (E.chartBounded_of_continuous hc) hN hH q hd ε hs hu
  have hx := K.many_read_limit E G H hc ε 0 (q+1) hs hu
  have hy := K.many_read_limit E G H hc ε (q+1) 0 hs hu
  have h := hx.2.2.add (hy.2.2.const_mul (orderWeight q))
  have hl := h.norm.sub ht.2.norm
  rw [norm_zero,sub_zero] at hl
  apply le_of_tendsto hl
  filter_upwards [ht.1] with R hR
  let f (l : b₀) (y : V) := (W₂) H R (i₀ l) y * K.manyTotal E G q ε s l y
  let d (l : b₀) (y : V) := (W₂) H R (i₀ l) y * K.manyRead E G ε 0 (q+1) s l y
  let z (l : b₀) (y : V) := (W₂) H R (i₀ l) y * K.manyRead E G ε (q+1) 0 s l y
  apply sub_le_iff_le_add'.mpr
  refine (high_mass_gap (orderWeight q) f d z hR (hx.2.1 R) (hy.2.1 R)).trans
    (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi l).const_mul s) ?_
  filter_upwards [small_full hr l] with y hY
  dsimp only [f,d,z]
  rw [mul_left_comm (orderWeight q),← mul_add,K.many_eval,← mul_sub,K.many_split]
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [manyResidual,foldGapAt,manyBend,hw,zero_mul,mul_zero,add_zero,
      Finset.sum_const_zero,norm_zero]
    exact mul_nonneg hs.le (hn l y)
  obtain ⟨hu₀,hu₁⟩ := height_bound (hr := hr) H R (i₀ l) y
  rw [norm_mul,Real.norm_of_nonneg hu₀]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu₁).trans (hb l y (hY hw))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
