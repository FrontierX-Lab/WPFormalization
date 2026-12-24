import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldGlobal

/-! Project the contraction error onto the exact second coefficient of the fixed curvature. -/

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

open Surface.Degree
variable (E : FixedClosed hr)

def projectedGap (ε : ℝ) (l : b₀) (j : ℕ) (y : V) :=
  let i := i₀ l
  let T := -(localized hr t ε).curvature.val i y
  let Q := Ω₁ i y
  let β := collisionAngular hr t ε i y
  let ξ := fderiv ℝ (K.moment i) y
  ((V₀).normalized S₀ l).realWeight y * (((j : ℝ) + 1) * fixedBend Q (E.form i y) T β ξ 2 j -
    fixedVolume Q (E.form i y) T 2 j)

theorem projected_gap_eq (ε : ℝ) (l : b₀) (j : ℕ) (y : V) :
    K.projectedGap E ε l j y = ∑ r : Fin (d₁ + 1), fixedWeight 2 r *
      K.foldGapAt (fun i z => node r • E.form i z) ε l j y := by
  dsimp only [projectedGap,foldGapAt,orderGap,fixedBend,fixedVolume]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem projected_gap_bound (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (ε : ℝ) (l : b₀) (j : ℕ) (hj : j < d₁) :
    ∃ (δ : ℝ) (B : V → ℝ), 0 < δ ∧ Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ y ∈ interior hr (i₀ l), 0 < K.moment (i₀ l) y → K.moment (i₀ l) y < δ →
        ‖K.projectedGap E ε l j y‖ ≤ K.moment (i₀ l) y ^ 3 * B y := by
  choose δ B hd hi hn hu using fun r : Fin (d₁ + 1) =>
    K.fold_majorant (fun i z => node r • E.form i z)
      (fun i => (hc i).const_smul (node r)) hK hN ε l j hj 1
  have ht : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ r, m < δ r :=
    eventually_all.mpr fun r => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hd r))
  obtain ⟨d,hd',hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨d,fun y => ∑ r, ‖fixedWeight 2 r‖ * B r y,hd',
    integrable_finsetSum _ fun r _ => (hi r).const_mul _,
    fun y => Finset.sum_nonneg fun r _ => mul_nonneg (norm_nonneg _) (hn r y),?_⟩
  intro y hy hm hm'
  rw [projected_gap_eq,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_mul,mul_left_comm (K.moment _ _ ^ 3)]
  exact mul_le_mul_of_nonneg_left (hu r y hy hm (hh ⟨hm,hm'⟩ r)) (norm_nonneg _)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
