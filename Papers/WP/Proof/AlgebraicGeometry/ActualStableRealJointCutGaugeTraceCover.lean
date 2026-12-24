import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTraceWeight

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

open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))


variable {i : Index (families (stable_succ hr))} {x τ : RealModel (WP.dimension g (n + 1))}

open Cycles

local notation "s₀" e:max => OpenSmoothChartArrows.source (Y₀) e
local notation "t₀" e:max => OpenSmoothChartArrows.target (Y₀) e
local notation "a₀" e:max => OpenSmoothChartArrows.arrow (Y₀) e
local notation "d₁" e:max x:max => fderiv ℝ (a₀ e) x

def weightTotal (S : K.PatchList) (j : J₀) (y : V) :=
  ∑ l, ∑ p ∈ S l, K.traceWeight p j y

theorem weightTotal_ge (S : K.PatchList) (l : b₀) (y : V) :
    K.patchSum (S l) y ≤ K.weightTotal S (i₀ l) y := by
  classical
  refine le_trans (b := ∑ p ∈ S l, K.traceWeight p (i₀ l) y)
    (Finset.sum_le_sum fun p _ => K.trace_ge p y) ?_
  exact Finset.single_le_sum (f := fun b => ∑ p ∈ S b, K.traceWeight p (i₀ l) y)
    (fun b _ => Finset.sum_nonneg fun p _ => K.trace_nonneg p _ _) (Finset.mem_univ l)

theorem weightTotal_smooth (S : K.PatchList) (j : J₀) (hx : x ∈ interior hr j) :
    ContDiffAt ℝ 1 (K.weightTotal S j) x :=
  ContDiffAt.sum fun _ _ => ContDiffAt.sum fun p _ => K.trace_smooth p j hx

theorem weightTotal_change (S : K.PatchList) (e : Arrow S₀) (hx : x ∈ (Y₀).overlap e) :
    K.weightTotal S (s₀ e) x = K.weightTotal S (t₀ e) ((a₀ e) x) :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun p _ => K.trace_change p e hx

theorem weightTotal_cover (hK : ActualReflection hr₁ K.J) (k : ℕ) :
    ∃ S : K.PatchList, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ l y,
      K.ringDensity k s l y ≠ 0 → 1 / 2 < K.weightTotal S (i₀ l) y := by
  choose S hS using K.patch_band hK k
  refine ⟨S,?_⟩
  filter_upwards [eventually_all.mpr hS] with s hs l y hy
  exact (hs l y hy).trans_le (K.weightTotal_ge S l y)

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
