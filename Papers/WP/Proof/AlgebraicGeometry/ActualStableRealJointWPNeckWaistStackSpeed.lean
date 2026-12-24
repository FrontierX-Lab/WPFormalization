import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackRead

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

open Physical.Boundary Physical.SmoothCurves Physical.Weak
open WP.V5.Local.WeilPetersson
variable {hr} {t} {a : ℝ} (K : MeasuredCut hr t a)
local notation "A" => Fin d₀ → ℝ
local notation "E" => RealModel d₀
local notation "π₁" => forgetMarking (P₁) 0
local notation "J" l:max => Cutoff.target (FiniteCover.piece (H₀) l)
local notation "σ" i:max => OpenLineSection.coord (sectionAt hr t) i
local notation "N" => Fin (Exists.choose (Drop.finite hr))
local notation "Y" i:max x:max => Pieces.curve (Q) i (c₁ x)

open Physical.Holonomy

theorem primary_speed (i : J₀) {m : E → X₁} {x : E} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y))
    {D : ReferencePants (R₁) (P₁) g} (F : ClassicalFNCoordinates D 0)
    {j : I₁} (hj : BasedWaist D j 0 t.succ) (hl : cuff D j (m x) < turnRadius)
    {Ω₀ : Alt d₀ 2} {τ : E} (ht : ∀ v, Ω₀ ![τ, v] = -fderiv ℝ (K.moment i) x v) :
    StackSpeed (hr := hr) (D := D) m x Ω₀ j τ := by
  let f := cuff D j ∘ m
  have hd : ContDiffAt ℝ 1 f x := hm.cuff_regular F j
  have hh : K.moment i =ᶠ[𝓝 x] (fun y => f y ^ 2 * (2 : ℝ)⁻¹) := by
    filter_upwards [he, hd.continuousAt.eventually (gt_mem_nhds hl)] with y hy hy'
    rw [MeasuredCut.moment, Function.comp_apply, hy]
    rw [← div_eq_mul_inv]
    exact (active_read h₁ K.stable F hj _ hy').1
  have ha := (hd.differentiableAt one_ne_zero).hasFDerivAt
  intro v
  rw [ht, hh.fderiv_eq, ((ha.pow 2).mul_const (2 : ℝ)⁻¹).fderiv]
  simp only [f, Function.comp_apply, Nat.reduceSub, pow_one,
    _root_.smul_apply, smul_eq_mul]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
