import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTraceCover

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

theorem patch_zero (p : K.PhasePatch i) (hy : x ∉ tsupport p.weight) :
    K.patchAngle p x = 0 ∧ K.patchCurvature p x = 0 := by
  have he : p.weight =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
  simp [patchAngle,patchCurvature,he.self_of_nhds,he.fderiv_eq,one_zero]

theorem patch_change (p : K.PhasePatch i) {j : J₀} (e : Arrow S₀)
    (h₁ : (Y₀).source e = j) (h₂ : (Y₀).target e = i) (hx : x ∈ (Y₀).overlap e)
    (hi : x ∈ K.strip j) (hn : liouville (Ω₁ j x) ≠ 0)
    (ht : ∀ z, (Ω₁ j x) ![τ, z] = -fderiv ℝ (K.moment j) x z) :
    let f := (Y₀).arrow e
    let L := fderiv ℝ f x
    (K.patchAngle p (f x)).compContinuousLinearMap L ![τ] = p.weight (f x) ∧
    fderiv ℝ (p.weight ∘ f) x τ = 0 ∧
    ∀ v, (K.patchCurvature p (f x)).compContinuousLinearMap L ![τ, v] =
      -fderiv ℝ (p.weight ∘ f) x v := by
  subst j i
  intro f L
  have hy := ((K.strip_change e x hx).mp hi).1
  have hj : DifferentiableAt ℝ f x := (((Y₀).smooth e).contDiffAt
    (((Y₀).overlapOpen e).mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨hn',ht'⟩ := K.velocity_transfer e hx hi hn ht
  obtain ⟨hα,hA⟩ := K.patch_contraction p hy hn' ht'
  rw [fderiv_comp x ((K.patch_smooth p hy).differentiableAt one_ne_zero) hj]
  refine ⟨?_,K.patch_speed p hy hn' ht',?_⟩
  · change K.patchAngle p (f x) (L ∘ ![τ]) = _
    rw [show L ∘ ![τ] = ![L τ] by funext r; fin_cases r; rfl]
    exact hα
  intro v
  change K.patchCurvature p (f x) (L ∘ ![τ,v]) = _
  rw [show L ∘ ![τ,v] = ![L τ,L v] by funext r; fin_cases r <;> rfl]
  exact hA _

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
