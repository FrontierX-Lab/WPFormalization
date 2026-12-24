import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleExact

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


theorem joined_flux (S : K.PatchList) (k : ℕ) (p : ℝ) (hx : x ∈ K.collar S i)
    (b c : ℝ) :
    boundaryFlux (K.joinedLevel S k p b i x) (K.joinedLevel S k p c i x) (K.unitAngle S i x)
      (fderiv ℝ (K.moment i) x) =
    boundaryFlux (K.joinedLevel S k p b i x) (K.joinedLevel S k p c i x) (K.connection i x)
      (fderiv ℝ (K.moment i) x) := by
  have hm := (K.strip_smooth i hx.1).continuousAt_fderiv one_ne_zero
  have hb := K.joined_level_closed S k p b hx
  have hc := K.joined_level_closed S k p c hx
  refine frequent_eq (boundary_continuous hb hc (K.unit_pair S hx.2.1 hx.2.2) hm)
    (boundary_continuous hb hc (K.strip_pair i hx.1) hm) ?_
  have hn := dense_rank (sectionFN (F₁) K.waist) (C₁) K.J _ K.cuffs i x hx.1.1.2
  refine (hn.and_eventually ((K.collar_open S i).eventually_mem hx)).mono ?_
  rintro y ⟨hrank,hy⟩
  obtain ⟨τ,ht,hT,hQ⟩ := K.regular_turn i hy.1.1.2 hrank
    (hy.1.2.trans (half_lt_self K.positive))
  have hz : fderiv ℝ (K.moment i) y τ = 0 := by
    have h := swap_pair (Ω₁ i y) τ τ
    rw [hQ] at h
    linarith
  have h₁ := (K.unit_direction S hy.1 hy.2.2 hrank hQ).1
  obtain ⟨h₂,h₃⟩ := K.joined_direction S k p hy hrank ht hT hQ
  unfold boundaryFlux
  rw [flux_angular _ _ _ (K.connection i y) _ τ ht hz,h₁,one_mul]
  · exact fun v _ => level_horizontal _ _ _ _ _ _ h₂ hQ h₃ v
  · intro v _
    rw [add_sub_cancel]
    exact level_horizontal _ _ _ _ _ _ h₂ hQ h₃ v


end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
