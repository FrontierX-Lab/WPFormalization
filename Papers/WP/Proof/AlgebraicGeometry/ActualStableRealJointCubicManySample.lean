import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyExchangeSample

/-! Recover each active curvature power from finitely many closed form samples. -/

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
variable (E : (realDiagram (arrows hr)).closedForms 2) (G W : CrossWeight hr)

theorem many_zero_mass (ε : ℝ) (r : ℕ) (s : ℝ)
    (hW : ∀ i y, W.value i y =
      G.value i y * iteratedDeriv r (rise s) (K.moment i y)) :
    K.manyMass (onInterior hr E) G ε 0 r s = K.manySample E W := by
  refine Finset.sum_congr rfl fun l _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [manyRead,manyDensity,onInterior]
  rw [orderVolume_zero,hW]
  ring

theorem many_cap_mass (ε : ℝ) (q : ℕ) (s : ℝ)
    (hW : ∀ i y, W.value i y = G.value i y * iteratedDeriv 0 (rise s) (K.moment i y)) :
    K.manyMass (onInterior hr E) G ε (q+1) 0 s =
      ∑ j : Fin (d₁+1), fixedWeight (q+1) j *
        K.manySample (E + node j • (-cotangentForm (localized hr t ε))) W := by
  let T := -cotangentForm (localized hr t ε)
  let M (j : Fin (d₁+1)) (l : b₀) (y : V) :=
    let i := i₀ l
    ((V₀).normalized S₀ l).realWeight y *
      (W.value i y * liouville (Ω₁ i y + (E + node j • T).val.val i y))
  have hi (j : Fin (d₁+1)) (l : b₀) : Integrable (M j l) :=
    K.many_sample_integrable (E + node j • T) W l
  refine Eq.trans ?_ (finite_average (fixedWeight (q+1)) M hi).2
  refine Finset.sum_congr rfl fun l _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [manyRead,manyDensity,onInterior]
  rw [← fixed_weight_volume,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let i := i₀ l
  have he : (E + node j • T).val.val i y =
      E.val.val i y + node j • (-(localized hr t ε).curvature.val i y) := rfl
  dsimp only [M]
  rw [hW,he,← add_assoc]
  ring

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
