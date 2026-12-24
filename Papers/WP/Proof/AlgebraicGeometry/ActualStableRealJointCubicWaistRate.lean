import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleRateScale

/-! The logarithmic marking scale in the original WP moment. -/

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


open Physical.Weak.Annuli
local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)




theorem marking_length_log {L u D R : ℝ} (hL : 0 < L) (hu : 0 < u)
    (hD : 0 < D) (hR : 0 < R) (hd : 4 * R * u ≤ D)
    (hl : L ^ 2 / 2 * (-Real.log u) ^ 2 ≤ 32 * Real.pi ^ 4) :
    L * Real.log (4 * R / D) ≤ 8 * Real.pi ^ 2 := by
  have he : Real.log (4 * R / D) ≤ -Real.log u := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by positivity) (by
      rw [le_inv_comm₀ (by positivity) hu,inv_div,le_div_iff₀ (by positivity)]
      rwa [mul_comm])
  apply (mul_le_mul_of_nonneg_left he hL.le).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith

theorem marking_rate (hx : x ∈ (Y₀).chart i)
    (hz : (sectionAt hr t).coord i x = 0) {R : ℝ} (hR : 0 < R)
    {D u : V → ℂ} (hc : ContinuousAt u x) (hu : u x ≠ 0)
    (hd : ∀ᶠ y in 𝓝 x, D y = (sectionAt hr t).coord i y * u y) :
    ∀ᶠ y in 𝓝 x, y ∈ interior hr i → ∀ L : ℝ, 0 < L → K.moment i y = L ^ 2 / 2 →
      L * Real.log (4 * R / ‖D y‖) ≤ 8 * Real.pi ^ 2 := by
  have ht := collision_log_bound hr (sectionFN (F₁) K.waist) K.O K.J K.reads i hx t hz (W₀ t)
  have ho := ((Y₀).chartOpen i).mem_nhds hx
  have hs := ((sectionAt hr t).smooth i).continuousOn.continuousAt ho
  have hw := ((W₀ t).smooth i).continuousOn.continuousAt ho
  have hl : 4 * R * ‖(sectionAt hr t).coord i x‖ * (W₀ t).value i x < ‖u x‖ := by
    rw [hz,norm_zero,mul_zero,zero_mul]
    exact norm_pos_iff.mpr hu
  filter_upwards [ht,hd,((continuousAt_const.mul hs.norm).mul hw).eventually_lt hc.norm hl,
    hc.eventually_ne hu] with y hy he hm hn hi L hL hL'
  have ht' : K.moment i y * (-Real.log ((ρ₀) i y)) ^ 2 ≤ 32 * Real.pi ^ 4 := hy hi.2
  rw [hL'] at ht'
  have hv := section_smooth_ne hr i hi.1 t hi.2.2
  rw [he,norm_mul]
  refine marking_length_log hL ((W₀ t).positive_sq _ hi.1 hv)
    (mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hn)) hR ?_ ht'
  apply le_trans _ (mul_le_mul_of_nonneg_left hm.le (norm_nonneg _))
  unfold Collision.Weight.squared
  simp only [Pi.mul_apply]
  exact le_of_eq (by ring)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
