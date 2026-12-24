import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTotal

/-! The complete error is a sum of diagonal and transverse contributions. -/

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
variable (E : FixedClosed hr) (G : CrossWeight hr)

def manyDensity (ε : ℝ) (p : ℕ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y * orderVolume (Ω₁ i y + E.form i y)
    (-(localized hr t ε).curvature.val i y) p

def manyBoundary (ε : ℝ) (q : ℕ) (s : ℝ) (l : b₀) (y : V) :=
  let i := i₀ l
  let m := K.moment i y
  G.value i y * (iteratedDeriv (q + 1) (rise s) m * K.manyDensity E ε 0 l y +
    orderWeight q * (rise s m * K.manyDensity E ε (q + 1) l y))

def manyBend (ε : ℝ) (j : ℕ) (l : b₀) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    bendCoeff (Ω₁ i y + E.form i y) (-(localized hr t ε).curvature.val i y)
      (collisionAngular hr t ε i y) (fderiv ℝ (G.value i) y) j

def manyResidual (ε : ℝ) (q : ℕ) (s : ℝ) (l : b₀) (j : ℕ) (y : V) :=
  let i := i₀ l
  G.value i y * (orderFactor j * iteratedDeriv (q - j + 1) (rise s) (K.moment i y) *
    K.foldGapAt E.form ε l j y) +
  orderWeight j * iteratedDeriv (q - j) (rise s) (K.moment i y) * K.manyBend E G ε j l y

theorem many_split (ε : ℝ) (q : ℕ) (s : ℝ) (l : b₀) (y : V) :
    K.manyTotal E G q ε s l y - K.manyBoundary E G ε q s l y =
      ∑ j ∈ Finset.range (q + 1), K.manyResidual E G ε q s l j y := by
  let i := i₀ l
  let w := ((V₀).normalized S₀ l).realWeight y
  let Q := Ω₁ i y + E.form i y
  let T := -(localized hr t ε).curvature.val i y
  let β := collisionAngular hr t ε i y
  let ξ := fderiv ℝ (K.moment i) y
  let m := K.moment i y
  let f (j : ℕ) := iteratedDeriv (q + 1 - j) (rise s) m
  let D (j : ℕ) := K.manyDensity E ε j l y
  let B (j : ℕ) := w * bendCoeff Q T β ξ j
  let Z (j : ℕ) := orderWeight j * f (j + 1) * K.manyBend E G ε j l y
  have he := order_cancel q f D B (fun j => K.foldGapAt E.form ε l j y) (fun j => by
    change ((j : ℝ) + 1) * (w * bendCoeff Q T β ξ j) = w * orderVolume Q T j +
      w * (((j : ℝ) + 1) * bendCoeff Q T β ξ j - orderVolume Q T j)
    ring)
  have hl : K.manyTotal E G q ε s l y = G.value i y * (∑ j ∈ Finset.range (q + 1),
      orderWeight j * (f j * B j + f (j + 1) * D (j + 1))) + ∑ j ∈ Finset.range (q + 1), Z j := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    unfold Z f
    rw [show q + 1 - j = q - j + 1 by omega,iteratedDeriv_succ,Nat.add_sub_add_right]
    dsimp only [manyTerm,manyBend,D,manyDensity,B,m,w,Q,T,β,ξ,i]
    ring
  have hrw : K.manyBoundary E G ε q s l y =
      G.value i y * (f 0 * D 0 + orderWeight q * f (q+1) * D (q+1)) := by
    have hlast : f (q + 1) = rise s m := by simp [f]
    rw [hlast,mul_assoc (orderWeight q)]
    rfl
  rw [hl,hrw,add_sub_right_comm,← mul_sub,← sub_sub,he,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  unfold Z f
  rw [show q + 1 - j = q - j + 1 by omega,Nat.add_sub_add_right]
  rfl

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
