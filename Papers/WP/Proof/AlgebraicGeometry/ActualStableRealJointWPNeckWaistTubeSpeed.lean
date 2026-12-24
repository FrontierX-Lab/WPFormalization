import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistDistance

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
namespace WaistTube
variable {K} {i : Index (families (stable_succ hr))} (T : WaistTube K i)

local notation "M₀" => motion hr T.frame T.slots T.marked
local notation "R₀" => slice hr T.frame T.slots T.marked
local notation "Z₀" => tubePoint hr T.frame T.slots T.marked T.period

local notation "Ω₁" x:max => K.N.metrics.curvature 0 i x
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

def Aligned (δ : ℝ) : Prop :=
  ∃ j ∈ T.slots, BasedWaist T.pants j 0 t.succ ∧
    (∀ m ∈ T.support, cuff T.pants j m < turnRadius) ∧
    ∀ m ∈ T.support, ∀ w : Outside.curves (P₁) 0 t.succ, Outside.distance m w.val < δ →
      ∃ q ∈ T.slots, q ≠ j ∧ Outside.project (T.pants.axis q).deck = w.val

theorem weight_speed {x τ : E} {m : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y)) (hx : x ∈ smoothOpen h₁ i)
    (hn : liouville (Ω₁ x) ≠ 0)
    (j : I₁) (hj : j ∈ T.slots)
    (ht : StackSpeed (hr := hr) (D := T.pants) m x (Ω₁ x) j τ) :
    fderiv ℝ (T.weight ∘ m) x τ = 0 := by
  obtain ⟨G, hg, hg'⟩ := K.marked_plots i hx hm he 1 T.pants T.frame
  let M := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  have hv : BorderedWP.move (P₁) 0 M 1 ∘ m = m := funext fun _ => M.action.one_smul _
  rw [hv] at hg hg'
  obtain ⟨c, hc₀, hc', hmc⟩ := waist_path (hr := hr) G hg _ hg' hn j ht
  have hs : ∀ᶠ r in 𝓝 (0 : ℝ), T.weight (m (c r)) = T.weight (m x) := by
    filter_upwards [hmc] with r hr'
    rw [hr', waistTurn_change G T.frame, ← waistStack_single hr T.frame T.slots T.nodup _ j hj]
    refine congrArg T.bump.weight (slice_stack hr T.frame T.slots T.nodup T.marked _
      (waistShift j r 0) ?_).2
    intro l hl
    have hlj : l ≠ j := fun h => hl (h.symm ▸ hj)
    simp [waistShift, hlj]
  have h : HasFDerivAt (T.weight ∘ m) (fderiv ℝ (T.weight ∘ m) x) (c 0) := by
    rw [hc₀]
    exact ((T.weight_regular hm).differentiableAt one_ne_zero).hasFDerivAt
  exact (h.comp_hasDerivAt 0 hc').unique
    ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hs)

theorem mass_primary {δ : ℝ} (ha : T.Aligned δ) {x τ : E} (hx : x ∈ smoothOpen h₁ i)
    (hn : liouville (Ω₁ x) ≠ 0)
    (ht : ∀ z, (Ω₁ x) ![τ, z] = -fderiv ℝ (K.moment i) x z) :
    fderiv ℝ T.mass x τ = 0 := by
  obtain ⟨j, hj, hb, hl, _⟩ := ha
  apply T.mass_speed
  intro m hm he hs
  exact T.weight_speed hm he hx hn j hj
    (primary_speed K i hm he T.frame hb (hl _ hs) ht)

theorem mass_secondary {δ : ℝ} (ha : T.Aligned δ) {x τ : E} (hx : x ∈ smoothOpen h₁ i)
    (hn : liouville (Ω₁ x) ≠ 0)
    {m : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y))
    (w : Outside.curves (P₁) 0 t.succ) (hw : Outside.distance (m x) w.val < min δ (1 / 2))
    (ht : ∀ z, (Ω₁ x) ![τ, z] =
      -(Outside.distance (m x) w.val * fderiv ℝ (Lw m w) x z)) :
    fderiv ℝ T.mass x τ = 0 := by
  obtain ⟨j, _, _, _, hL⟩ := ha
  apply T.mass_speed
  intro m' hm' he' hs
  have ho := (he.and he').mono fun _ hy => hy.1.symm.trans hy.2
  obtain ⟨v, hv, hd⟩ := distance_match (hr := hr) hm hm' ho w (lt_min_iff.mp hw).2
  obtain ⟨q, hq, _, heq⟩ := hL _ hs v (hv.trans_lt (lt_min_iff.mp hw).1)
  have h₀ : (Lw m' v) = cuff T.pants q ∘ m' := by
    funext y
    rw [← heq, Outside.distance_cuff]
    rfl
  apply T.weight_speed hm' he' hx hn q hq
  intro z
  rw [ht, ← hv, ← hd, h₀, ← heq, Outside.distance_cuff]

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
