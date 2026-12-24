import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeActual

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
local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

structure HorizontalPatch (i : J₀) (δ : ℝ) where
  base : K.PhasePatch i
  centered : base.CenteredPatch
  shift : E → ℝ
  weight : E → ℝ
  domain : Set E
  isOpen : IsOpen domain
  inside : domain ⊆ interior hr i
  withinBase : domain ⊆ base.domain
  bounds : ∀ y, weight y ∈ Icc (0 : ℝ) 1
  smooth : ContDiff ℝ 1 weight
  compact : HasCompactSupport weight
  covered : tsupport weight ⊆ domain
  regular : ∀ x ∈ domain, ContDiffAt ℝ 1 shift x
  primary : ∀ x ∈ domain, liouville (Ω₁ i x) ≠ 0 → ∀ τ,
    (∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z) →
    liftedAngle hr t i shift x ![τ] = 1 ∧ fderiv ℝ weight x τ = 0
  secondary : ∀ x ∈ domain, liouville (Ω₁ i x) ≠ 0 →
    ∀ m : E → X₁, Represented m x → (∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y)) →
    ∀ w : Outside.curves (P₁) 0 t.succ, Outside.distance (m x) w.val < δ →
    ∀ τ, (∀ z, (Ω₁ i x) ![τ, z] =
      -(Outside.distance (m x) w.val * fderiv ℝ (Lw m w) x z)) →
    liftedAngle hr t i shift x ![τ] = 0 ∧ fderiv ℝ weight x τ = 0

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
