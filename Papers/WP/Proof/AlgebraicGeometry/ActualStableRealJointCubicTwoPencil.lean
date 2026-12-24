import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoMove
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityFluxWeight

/-! Integrate any smooth compact curvature background against the actual WP power pencil. -/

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

theorem fixed_sample_integrable (E : I₁ → V → Alt d₁ 2)
    (hc : ∀ i, ContinuousOn (E i) ((Y₀).chart i)) (l : b₀) :
    Integrable fun y => ((V₀).normalized S₀ l).realWeight y *
      liouville (Ω₁ (i₀ l) y + E (i₀ l) y) := by
  have ht := (mixed_limit K.N K.height _ (K.bound l) (E (i₀ l))
    ((hc _).mono (fun _ hy => ((V₀).piece l).inside hy))).1
  simp_rw [full_weight] at ht
  exact ht

theorem fixed_degree_integrable (E : I₁ → V → Alt d₁ 2)
    (hc : ∀ i, ContinuousOn (E i) ((Y₀).chart i)) (l : b₀) (p : ℕ) :
    Integrable fun y => ((V₀).normalized S₀ l).realWeight y *
      orderVolume (Ω₁ (i₀ l) y) (E (i₀ l) y) p := by
  simp_rw [← fixed_weight_volume, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  have hh := K.fixed_sample_integrable (fun j y => node i • E j y)
    (fun j => (hc j).const_smul (node i)) l
  exact (hh.const_mul (fixedWeight p i)).congr (Eventually.of_forall
    fun _ => mul_left_comm _ _ _)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
