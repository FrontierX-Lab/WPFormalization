import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleRateScale

/-! A uniform bound for the angular rate on the compact core. -/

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

private theorem core_local_rate (hx : x ∈ (Y₀).chart i) (hu : (ρ₀) i x ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∈ smoothOpen hr₁ i →
      K.moment i y * scale (K.coreRadius i y) ≤ C := by
  have hc : ContinuousAt ((ρ₀) i) x :=
    ((W₀ t).smooth_sq (sectionAt hr t) i).continuousOn.continuousAt
      (((Y₀).chartOpen i).mem_nhds hx)
  have hl : (ρ₀) i x < 1 := hu.trans_lt (by norm_num)
  have hu' : ∀ᶠ y in 𝓝 x, (ρ₀) i y < 1 := hc.eventually (gt_mem_nhds hl)
  by_cases hz : (sectionAt hr t).coord i x = 0
  · refine ⟨2 + 64 * Real.pi ^ 4, by positivity, ?_⟩
    filter_upwards [K.rate_near hx hz, K.core_germ hx, hu',
      ((Y₀).chartOpen i).eventually_mem hx] with y hy he hyu hyc hs
    rw [he]
    exact hy ⟨hyc, hs⟩ hyu.le
  have hp : 0 < (ρ₀) i x := (W₀ t).positive_sq _ hx hz
  have hd : 0 < 1 - Real.log ((ρ₀) i x) := by
    linarith [Real.log_nonpos hp.le hl.le]
  have hf : ContinuousAt (fun y => 1 - Real.log ((ρ₀) i y)) x :=
    continuousAt_const.sub (hc.log hp.ne')
  have hs : ContinuousAt (fun y => scale ((ρ₀) i y)) x :=
    hf.mul (continuousAt_const.add (hf.log hd.ne'))
  refine ⟨scale ((ρ₀) i x) + 1, add_nonneg (scale_pos hp hl.le).le zero_le_one, ?_⟩
  have hb : ∀ᶠ y in 𝓝 x, scale ((ρ₀) i y) < scale ((ρ₀) i x) + 1 :=
    hs.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hb, K.core_germ hx, hu', hc.eventually (lt_mem_nhds hp)] with y hy he hu₁ hp₁ _
  rw [he]
  exact le_trans (mul_le_of_le_one_left (scale_pos hp₁ hu₁.le).le
    (pairMoment_bounds 0 t.succ (K.projection i y)).2) hy.le

theorem core_rate (l : b₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K.compactCore l ∩ smoothOpen hr₁ (i₀ l),
      K.moment (i₀ l) y * scale (K.coreRadius (i₀ l) y) ≤ C := by
  apply (K.core_compact l).induction_on
    (p := fun S => ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ S ∩ smoothOpen hr₁ (i₀ l),
      K.moment (i₀ l) y * scale (K.coreRadius (i₀ l) y) ≤ C)
  · exact ⟨0, le_rfl, fun _ h => (Set.notMem_empty _ h.1).elim⟩
  · rintro _ _ h ⟨C, hc, he⟩
    exact ⟨C, hc, fun y hy => he y ⟨h hy.1, hy.2⟩⟩
  · rintro _ _ ⟨C, hc, he⟩ ⟨D, _, hf⟩
    refine ⟨max C D, hc.trans (le_max_left _ _), fun y hy => ?_⟩
    exact hy.1.elim (fun ha => le_max_of_le_left (he y ⟨ha, hy.2⟩))
      (fun ha => le_max_of_le_right (hf y ⟨ha, hy.2⟩))
  intro x hx
  have hc : x ∈ (Y₀).chart (i₀ l) := ((V₀).piece l).inside hx.1
  obtain ⟨C, hC, h⟩ := K.core_local_rate hc hx.2
  exact ⟨_, mem_nhdsWithin_of_mem_nhds h, C, hC, fun _ hy => hy.1 hy.2⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
