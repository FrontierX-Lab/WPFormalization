import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeSecondVector
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripMass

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

def slope (j : ℕ) (i : J₀) (x : V) : V →L[ℝ] ℝ :=
  (factor a (K.δ i j x) (K.moment i x) - 1) • fderiv ℝ (K.moment i) x +
    widthSlope ((a - K.moment i x) / K.δ i j x) • fderiv ℝ (K.δ i j) x

theorem strip_slope (j : ℕ) (i : J₀) {x : V} (hx : x ∈ K.strip i) :
    K.slope j i x = -fderiv ℝ (K.moment i) x ∧
    K.primitive j i x = (a - K.moment i x) • K.connection i x := by
  obtain ⟨hp,hd,_⟩ := K.widths.2.1 i x hx.1.2 j
  have ht : K.moment i x + K.δ i j x < a := by linarith [hx.2]
  have hw := slope_right ((one_lt_div hp).mpr (show K.δ i j x < a - K.moment i x by linarith))
  obtain ⟨he,hf⟩ := correction_exact hp ht
  constructor
  · rw [slope,hf,hw,zero_smul,add_zero,zero_sub,neg_smul,one_smul]
  · change correction a (K.δ i j x) (K.moment i x) • K.connection i x = _
    rw [he]

theorem turn_read (j : ℕ) (i : J₀) (x u v : V) :
    (B₂ j i x) ![u,v] = (Ω₁ i x) ![u,v] +
      (correction a (K.δ i j x) (K.moment i x) * K.bending i x ![u,v] +
        (K.slope j i x u * K.connection i x ![v] - K.slope j i x v * K.connection i x ![u])) := by
  change ((Ω₁ i x) + (correction a (K.δ i j x) (K.moment i x) •
    K.bending i x + realModelOneWedge (K.slope j i x) (K.connection i x)) : Alt d₀ 2) ![u,v] = _
  rw [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,realModelOneWedge_apply,Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  simp [h₀,h₁,sub_eq_add_neg]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
