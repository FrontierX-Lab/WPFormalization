import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTwoFirst

/-! The physical pair and the slow cap at arbitrary positive orders. -/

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

def pairHighCap (u : Fin n) (p q : ℕ) (ε s : ℝ) :=
  orderWeight p * ∑ l, ∫ y,
    iteratedDeriv (q + 1) (rise (s ^ 2)) (K.otherMoment τ u (i₀ l) y) *
    (rise s (K.moment (i₀ l) y) * K.heightCapCoeff p ε l y)

def pairHighBase (u : Fin n) (p q : ℕ) (s : ℝ) :=
  ∑ l, ∫ y, iteratedDeriv (q + 1) (rise (s ^ 2)) (K.otherMoment τ u (i₀ l) y) *
    K.baseDensity (iteratedDeriv (p + 1) (rise s)) l y

def highRise (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (q : ℕ) {r : ℝ} (hs : 0 < r) (hv : 3 * r ≤ b / 4) : CrossWeight hr :=
  let h := (cross_rise_profile hs hv (q + 1)).choose_spec.choose_spec
  K.jointProfile L hK hL τ (order_rise_smooth r (q + 1)) h.2.2 h.2.1

theorem high_rise_deriv (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (q : ℕ) {r : ℝ} (hs : 0 < r) (hv : 3 * r ≤ b / 4)
    (i : I₁) {y : V} (hy : y ∈ interior hr i) :
    fderiv ℝ ((K.highRise L τ hK hL q hs hv).value i) y =
      iteratedDeriv (q + 2) (rise r) (K.otherMoment τ u i y) •
        fderiv ℝ (K.otherMoment τ u i) y := by
  let h := (cross_rise_profile hs hv (q + 1)).choose_spec.choose_spec
  rw [iteratedDeriv_succ]
  exact K.joint_profile_deriv L hK hL τ (order_rise_smooth r (q + 1)) h.2.2 h.2.1 i hy

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
