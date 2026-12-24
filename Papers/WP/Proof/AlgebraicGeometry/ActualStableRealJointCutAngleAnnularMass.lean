import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCore

/-! Compare the angular term of the level integral on the whole physical annulus. -/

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


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}


def coreMass (ε δ : ℝ) (l : b₀) :=
  (K.capCore δ (i₀ l)).indicator (K.oneFactor ε ε l)

def capRing (ε δ : ℝ) (l : b₀) (y : V) :=
  K.coreMass ε δ l y - K.oneFactor ε δ l y

theorem core_integrable (ε δ : ℝ) (l : b₀) : Integrable (K.coreMass ε δ l) :=
  ((K.one_factor_sum ε ε).1 l).indicator (K.core_open δ _).measurableSet

theorem ring_integrable (ε δ : ℝ) (l : b₀) : Integrable (K.capRing ε δ l) :=
  (K.core_integrable ε δ l).sub ((K.one_factor_sum ε δ).1 l)

theorem cap_ring_support {δ ε : ℝ} (hp : 0 < δ) (he : δ ≤ ε) (l : b₀) (y : V)
    (hy : K.capRing ε δ l y ≠ 0) :
    y ∈ (Y₀).chart (i₀ l) ∧
    (W₀ t).squared (sectionAt hr t) (i₀ l) y ∈ Set.Icc (δ / 4) (δ / 2) := by
  have hc : y ∉ K.capCore δ (i₀ l) := by
    intro h
    apply hy
    rw [capRing,coreMass,Set.indicator_of_mem h,oneFactor,oneFactor,K.core_curvature hp he h,
      sub_self]
  have hn : K.oneFactor ε δ l y ≠ 0 := by
    intro h
    apply hy
    rw [capRing,coreMass,Set.indicator_of_notMem hc,h,sub_zero]
  have hw : ((V₀).normalized S₀ l).realWeight y ≠ 0 := by
    intro h
    exact hn (by rw [oneFactor,h,zero_mul])
  have hx : y ∈ (Y₀).chart (i₀ l) :=
    ((V₀).normalized S₀ l).inside (((V₀).normalized S₀ l).supported _ hw)
  exact ⟨hx,le_of_not_gt (fun h => hc ⟨hx,h⟩),
    le_of_not_gt (fun h => hn (K.one_factor_off ε hp l y hx h))⟩

theorem core_limit (ε : ℝ) (l : b₀) :
    Tendsto (fun δ => ∫ y, K.coreMass ε δ l y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  suffices Tendsto (fun δ => ∫ y, K.coreMass ε δ l y) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _ : V, (0 : ℝ))) by simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖K.oneFactor ε ε l y‖)
    (Eventually.of_forall fun δ => (K.core_integrable ε δ l).aestronglyMeasurable)
    ?_ ((K.one_factor_sum ε ε).1 l).norm ?_
  · filter_upwards with δ
    filter_upwards with y
    by_cases h : y ∈ K.capCore δ (i₀ l) <;> simp [coreMass,h]
  filter_upwards [section_nonzero_ae hr t (i₀ l)] with y hy
  apply tendsto_const_nhds.congr'
  by_cases h : y ∈ (Y₀).chart (i₀ l)
  · have hp := (W₀ t).positive_sq (sectionAt hr t) h (hy h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with δ hd
    have hu : y ∉ K.capCore δ (i₀ l) := by
      intro hh
      have hv : (W₀ t).squared (sectionAt hr t) (i₀ l) y < δ / 4 := hh.2
      linarith
    exact (Set.indicator_of_notMem hu _).symm
  filter_upwards with δ
  exact (Set.indicator_of_notMem (show y ∉ K.capCore δ (i₀ l) from fun hy => h hy.1) _).symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
