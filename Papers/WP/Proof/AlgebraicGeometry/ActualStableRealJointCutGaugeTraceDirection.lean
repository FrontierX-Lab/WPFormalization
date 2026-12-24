import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTraceForms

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

theorem trace_direction (p : K.PhasePatch i) (j : J₀) (hx : x ∈ K.strip j)
    (hn : liouville (Ω₁ j x) ≠ 0)
    (ht : ∀ z, (Ω₁ j x) ![τ, z] = -fderiv ℝ (K.moment j) x z) :
    K.traceAngle p j x ![τ] = K.traceWeight p j x ∧ fderiv ℝ (K.traceWeight p j) x τ = 0 ∧
    ∀ v, K.traceBend p j x ![τ, v] = -fderiv ℝ (K.traceWeight p j) x v := by
  obtain ⟨J,hJ,e,he,h⟩ := K.trace_expansion p j hx.1
  let w := fun l => p.weight ∘ (Y₀).arrow (e l)
  have heq : K.traceWeight p j =ᶠ[𝓝 x] fun y => ∑ l, w l y := h.mono fun _ hy => hy.1
  have hd (l : J) : DifferentiableAt ℝ (w l) x :=
    ((K.patch_smooth p (he l).2.2.2.2).differentiableAt one_ne_zero).comp x
      ((((Y₀).smooth (e l)).contDiffAt
        (((Y₀).overlapOpen _).mem_nhds (he l).2.2.1)).differentiableAt (by simp))
  have hw : HasFDerivAt (fun y => ∑ l, w l y) (∑ l, fderiv ℝ (w l) x) x :=
    HasFDerivAt.fun_sum (fun l _ => (hd l).hasFDerivAt)
  have hc := fun l => K.patch_change p (e l) (he l).1 (he l).2.1 (he l).2.2.1 hx hn ht
  rw [heq.fderiv_eq,hw.fderiv,h.self_of_nhds.1,h.self_of_nhds.2.1,h.self_of_nhds.2.2]
  simp only [ContinuousAlternatingMap.sum_apply,_root_.sum_apply,← Finset.sum_neg_distrib]
  exact ⟨Finset.sum_congr rfl fun l _ => (hc l).1,
    Finset.sum_eq_zero fun l _ => (hc l).2.1,
    fun v => Finset.sum_congr rfl fun l _ => (hc l).2.2 v⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
