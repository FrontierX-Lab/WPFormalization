import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeDensity

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0

def ringDensity (k : ℕ) (s : ℝ) (l : Fin (finite hr).choose) (y : V) :=
  deriv (rise s) (K.momentAt l y) * K.densityAt k l y

theorem test_ring (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (k : ℕ) {s : ℝ} (hs : 0 < s) (hu : 2 * s < a / 4) :
    (∀ l, Integrable (K.ringDensity k s l)) ∧
    a * (∑ l, ∫ y, K.ringDensity k s l y) = K.sectionIntegral k := by
  have ht : OnStrip (a / 4) (deriv (rise s)) := by
    refine ⟨s,2 * s,hs,hu,?_⟩
    intro t hn
    rcases le_or_gt t s with h|h
    · exact rise_first hs h
    exact rise_last hs (le_of_not_gt fun ht => hn ⟨h,ht⟩)
  refine K.fixed_density hK hT k (contDiff_one_iff_deriv.mp (rise_smooth s)).2 ht ?_
  have he : (∫ x in s..(2 * s), deriv (rise s) x) = ∫ x, deriv (rise s) x := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    exact ⟨lt_of_not_ge (fun h => hx (rise_first hs h)),
      le_of_not_gt fun h => hx (rise_last hs h.le)⟩
  rw [← he,rise_mass hs]

theorem ring_support (k : ℕ) {s : ℝ} (hs : 0 < s) (l : Fin (finite hr).choose) (y : V)
    (hy : K.ringDensity k s l y ≠ 0) :
    ((V₀).normalized S₀ l).realWeight y ≠ 0 ∧ y ∈ interior hr ((V₀).piece l).target ∧
    K.barrier k ((V₀).piece l).target y ≠ 0 ∧ K.momentAt l y < 2 * s := by
  have hn := right_ne_zero_of_mul hy
  unfold densityAt sectionMass stripWeight at hn
  by_cases h : y ∈ K.strip ((W₁).chart l)
  · rw [Set.indicator_of_mem h] at hn
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hn),h.1,
      right_ne_zero_of_mul (left_ne_zero_of_mul hn),
      lt_of_not_ge fun hu => left_ne_zero_of_mul hy (rise_last hs hu)⟩
  exact False.elim (hn (Set.indicator_of_notMem h _))

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
