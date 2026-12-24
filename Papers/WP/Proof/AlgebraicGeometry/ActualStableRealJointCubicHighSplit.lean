import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighTailTerm

/-! Telescope the Stokes identity at arbitrary bidegree. -/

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
variable (E : FixedClosed hr) (p q : ℕ)

def highStart (s : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  iteratedDeriv (q + 1) (rise s) (K.moment i y) * (((V₀).normalized S₀ l).realWeight y *
    orderVolume (Ω₁ i y) (E.form i y) (p + 1))

def highDensity (ε : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    fixedVolume (Ω₁ i y) (E.form i y)
      (-(localized hr t ε).curvature.val i y) (p + 1) (q + 1)

def highError (ε s : ℝ) (l : b₀) (y : V) :=
  K.highFixedTerm E p q ε s l y - (K.highStart E p q s l y +
    orderWeight q * (rise s (K.moment (i₀ l) y) * K.highDensity E p q ε l y))

theorem high_split (ε s : ℝ) (l : b₀) (y : V) :
    K.highError E p q ε s l y =
      ∑ j ∈ Finset.range (q + 1), orderFactor j *
        iteratedDeriv (q - j + 1) (rise s) (K.moment (i₀ l) y) *
          K.highProjection E p ε l j y := by
  let i := i₀ l
  let w := ((V₀).normalized S₀ l).realWeight y
  let Q := Ω₁ i y
  let T := -(localized hr t ε).curvature.val i y
  let β := collisionAngular hr t ε i y
  let ξ := fderiv ℝ (K.moment i) y
  let m := K.moment i y
  let f (j : ℕ) := iteratedDeriv (q + 1 - j) (rise s) m
  let D (j : ℕ) := w * fixedVolume Q (E.form i y) T (p + 1) j
  let B (j : ℕ) := w * fixedBend Q (E.form i y) T β ξ (p + 1) j
  have he := order_cancel q f D B (fun j => K.highProjection E p ε l j y) (fun j => by
    change _ = _ + w * (((j : ℝ) + 1) * fixedBend Q (E.form i y) T β ξ (p + 1) j -
      fixedVolume Q (E.form i y) T (p + 1) j)
    unfold D B
    ring)
  have hl : K.highFixedTerm E p q ε s l y = ∑ j ∈ Finset.range (q + 1),
      orderWeight j * (f j * B j + f (j + 1) * D (j + 1)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    unfold f
    rw [show q + 1 - j = q - j + 1 by omega,iteratedDeriv_succ,Nat.add_sub_add_right]
    dsimp only [fixedPowerTerm,fixedPowerFlux,fixedPowerCoeff,D,B,m,w,Q,T,β,ξ,i]
    ring
  have hrw : f 0 * D 0 = K.highStart E p q s l y := by
    rw [show D 0 = w * orderVolume Q (E.form i y) (p + 1) by
      unfold D; rw [fixed_volume_zero]]
    rfl
  have hlast : f (q + 1) = rise s m := by simp [f]
  rw [← hl,hrw,hlast,mul_assoc (orderWeight q),sub_sub] at he
  refine he.trans (Finset.sum_congr rfl fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  unfold f
  rw [show q + 1 - j = q - j + 1 by omega]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
