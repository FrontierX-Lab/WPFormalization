import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistOutsideUniform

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

theorem stack_period_near (i : J₀) {D : ReferencePants (R₁) (P₁) g}
    {F : ClassicalFNCoordinates D 0} {S : List I₁} (hS : S.Nodup)
    {m : E → X₁} {x : E} {b : E → (A) → E}
    (h : ∀ᶠ y in 𝓝 x, StackAt K i F S (m y) y (b y))
    (hc : Continuous (uncurry b)) {k : ℕ}
    (hp : ∀ j v, b x (waistShift j k v) = b x v) :
    ∀ᶠ y in 𝓝 x, ∀ j v, b y (waistShift j k v) = b y v := by
  obtain ⟨h₀, _, he⟩ := h.self_of_nhds
  obtain ⟨hx, _, hf⟩ := he 0
  rw [h₀] at hx hf
  obtain ⟨Z, hZ, hu⟩ := stack_germ K i hx hf
  apply eventually_all.mpr
  intro j
  have hc' : Continuous (fun y => b y (waistShift j k 0)) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hc₀ : Tendsto (fun y => b y (waistShift j k 0)) (𝓝 x) (𝓝 x) := by
    simpa only [hp, h₀] using hc'.tendsto x
  filter_upwards [h, hZ, hc₀ hZ] with y hy hy' hy''
  have hq (v) : K.projection i (b y (waistShift j k v)) = K.projection i (b y v) := by
    rw [(hy.2.2 _).2.1, (hy.2.2 _).2.1, waistStack_shift hr F S hS]
    by_cases hj : j ∈ S
    · have hv := (waistTurn_periodic F j (waistStack hr F S v (m y))).nat_mul k 0
      simpa [hj, waistTurn_zero] using hv
    simp [hj, waistTurn_zero]
  have hd : Continuous (b y ∘ waistShift j k) := hy.2.1.comp
    ((waistShift_regular j).continuous.comp (continuous_id.prodMk continuous_const))
  have ht := stack_unique K i _ _ hd hy.2.1
    (fun v => ⟨(hy.2.2 _).1, (hy.2.2 v).1, hq v, (hy.2.2 _).2.2⟩)
    (hu hy'' (hy.1.symm ▸ hy') (hq 0))
  exact congrFun ht

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
