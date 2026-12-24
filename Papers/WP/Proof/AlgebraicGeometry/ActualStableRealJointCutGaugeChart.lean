import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseCut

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

variable {σ : PositiveInternalCuffLengths g (n + 1) →
    MarkedClass (actualWPPeripheral g (n + 1) (stable_succ hr)) 0}
    (hσ : WaistSection (actualWPPants g (n + 1) (stable_succ hr)) σ)
    (J : Identification g (actualBorderedInversePrecompositionAction
      (actualWPPeripheral g (n + 1) (stable_succ hr)) 0
      (actualGeometricMarkingGroup (actualWPPeripheral g (n + 1) (stable_succ hr)))))
    (O : OrbifoldMeasureCharts (actualWPPeripheral g (n + 1) (stable_succ hr))
      (sectionFN (actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)) hσ)
      (actualGeometricMarkingGroup (actualWPPeripheral g (n + 1) (stable_succ hr)))
      (actualBorderedInversePrecompositionAction
        (actualWPPeripheral g (n + 1) (stable_succ hr)) 0
        (actualGeometricMarkingGroup (actualWPPeripheral g (n + 1) (stable_succ hr))))
      (actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)))
    {p q : Fin (n + 1)}
local notation "L₁" => J.point hr₁ (sectionFN (F₁) hσ) O

theorem chart_lift {α : J₀ → V → Alt d₀ 2}
    (hB : Recharts (hr := hr₁) (C₁) J α)
    (i : J₀) (x : V) (hx : x ∈ smoothOpen hr₁ i) :
    ∃ m : V → MarkedClass (P₁) 0, Physical.Holonomy.Represented m x ∧
      ∀ᶠ z in 𝓝 x, L₁ i z = forgetMarking (P₁) 0 (m z) := by
  obtain ⟨m,hu,he⟩ := (hB i x hx).1
  refine ⟨m,hu,?_⟩
  filter_upwards [(smooth_open hr₁ i).eventually_mem hx,he] with z hz hb
  obtain ⟨_,hb⟩ := hb
  exact (J.point_eq hr₁ (sectionFN (F₁) hσ) O hz).trans hb

theorem chart_cut_weak {α : J₀ → V → Alt d₀ 2}
    (hB : Recharts (hr := hr₁) (C₁) J α)
    (hs : 2 < 2 * g + (n - 1)) (hp : p ≠ q)
    {a : ℝ} (ha : a ≤ (turnRadius / 2) ^ 2 / 2)
    (A : TurnAtlas hr₁ p q) {δ} (hd : Shrinks (hr := hr₁) a δ)
    (j : ℕ) (i : J₀) (x : V) (hx : x ∈ smoothOpen hr₁ i) :
    Weak.Differentials (circle a (pairMoment p q ∘ L₁ i) (δ i j)
      (fun y => (A.forms (L₁ i) y).1))
      (turn a (pairMoment p q ∘ L₁ i) (δ i j)
        (fun y => (A.forms (L₁ i) y).1) (fun y => (A.forms (L₁ i) y).2)) x := by
  obtain ⟨m,hm,he⟩ := chart_lift hr hσ J O hB i x hx
  obtain ⟨hr,_,hc⟩ := hd.2.1 i x hx j
  exact A.forms_cut hs hp hm he ha (hc.of_le (by simp)) hr

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
