import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeightedSquare

/-! Cancel the intermediate degree and retain both true square coefficients. -/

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

def foldStart (s : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  iteratedDeriv 2 (rise s) (K.moment i y) * (((V₀).normalized S₀ l).realWeight y *
    orderVolume (Ω₁ i y) (E.form i y) 2)

def foldError (ε s : ℝ) (l : b₀) (y : V) :=
  K.fixedFirstTerm E ε s l y - (K.foldStart E s l y -
    2 * (rise s (K.moment (i₀ l) y) * K.fixedSquareDensity E ε l y))

theorem fold_split (ε s : ℝ) (l : b₀) (y : V) :
    K.foldError E ε s l y =
      iteratedDeriv 2 (rise s) (K.moment (i₀ l) y) * K.projectedGap E ε l 0 y -
      iteratedDeriv 1 (rise s) (K.moment (i₀ l) y) * K.projectedGap E ε l 1 y := by
  dsimp only [foldError,foldStart,fixedFirstTerm,fixedPowerTerm,fixedPowerFlux,
    fixedPowerCoeff,fixedSquareDensity,projectedGap]
  simp only [fixed_volume_zero, Nat.cast_zero,Nat.cast_one,iteratedDeriv_succ,
    iteratedDeriv_zero, Nat.reduceAdd]
  ring

theorem fold_off (ε s : ℝ) (l : b₀) (y : V)
    (hw : ((V₀).normalized S₀ l).realWeight y = 0) : K.foldError E ε s l y = 0 := by
  rw [fold_split]
  simp only [projectedGap,hw,zero_mul,mul_zero,sub_zero]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
