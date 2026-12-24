import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhaseRank

/-! The angular speed is one and the weight is constant under each normalized waist twist. -/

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

variable {U : Set (RealModel (WP.dimension g (n + 1)))}
  {v B : RealModel (WP.dimension g (n + 1)) → ℝ}
  {b : RealModel (WP.dimension g (n + 1)) → ℝ → RealModel (WP.dimension g (n + 1))}
  {w : RealModel (WP.dimension g (n + 1)) → ℂ}
  {x τ : RealModel (WP.dimension g (n + 1))}

theorem phase_deriv (i : J₀) (hx : x ∈ interior hr i) (hn : liouville (Ω₁ i x) ≠ 0)
    (hxτ : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z)
    (h : K.PhaseAt i U v b B w x) : HasDerivAt (b x) τ 0 := by
  obtain ⟨⟨Z,hZ,hj⟩,c,hc,hd,he⟩ := K.phase_rank i hx hn hxτ h.1
  obtain ⟨_,_,_,_,_,_,hb,hb',ha⟩ := h
  have hb₀ : Tendsto (b x) (𝓝 0) (𝓝 x) := by
    simpa only [hb] using (hb'.tendsto 0)
  have hc₀ : Tendsto c (𝓝 0) (𝓝 x) := by simpa only [hc] using hd.continuousAt.tendsto
  obtain ⟨m,hm⟩ := Quot.exists_rep (K.projection i x)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hb₀ hZ,hc₀ hZ,he] with r hr' hr'' ht
  exact hj hr' hr'' (((ha r).2.2.2.1 (toMarkedClass m) hm).symm.trans
    (ht (toMarkedClass m) hm))

theorem phase_speeds (i : J₀) (hx : x ∈ interior hr i) (hn : liouville (Ω₁ i x) ≠ 0)
    (hxτ : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z)
    (hv : RegularRead hr (K.projection i) (fun y => (v y : ℂ)) x)
    (h : K.PhaseAt i U v b B w x) :
    fderiv ℝ v x τ = 0 ∧ fderiv ℝ w x τ = w x * (2 * (Real.pi : ℂ) * Complex.I) := by
  have hd := K.phase_deriv i hx hn hxτ h
  have hw := K.phase_regular i hx h
  obtain ⟨_,_,_,_,_,hz,hb,_,ha⟩ := h
  have hh : HasFDerivAt w (fderiv ℝ w x) (b x 0) := by
    rw [hb]
    exact (hw.differentiableAt one_ne_zero).hasFDerivAt
  have hv' : HasFDerivAt v (fderiv ℝ v x) (b x 0) := by
    rw [hb]
    exact ((K.weight_regular i hx hv).differentiableAt one_ne_zero).hasFDerivAt
  constructor
  · exact (hv'.comp_hasDerivAt 0 hd).unique ((hasDerivAt_const (0 : ℝ) (v x)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => (ha r).2.2.2.2.2.2))
  · have h' := (wave_speed (w := w) (b := b x) hz (fun r => (ha r).2.2.2.2.2.1) 0).1
    rw [hb] at h'
    exact (hh.comp_hasDerivAt 0 hd).unique h'

theorem phase_angle (i : J₀) (hx : x ∈ interior hr i) (hn : liouville (Ω₁ i x) ≠ 0)
    (hxτ : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z)
    (h : ∀ᶠ y in 𝓝 x, K.PhaseAt i U v b B w y) : liftedAngle hr t i B x ![τ] = 1 := by
  have h' := h.self_of_nhds
  have hd := K.phase_deriv i hx hn hxτ h'
  have hne := section_nonzero hr t i hx.1 hx.2.2
  have hz := ((sectionAt hr t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hx.1)
  obtain ⟨_,hB,hw,_,_,_,hb,_,ha⟩ := h'
  have hb₀ : Tendsto (b x) (𝓝 0) (𝓝 x) := by simpa only [hb] using hd.continuousAt.tendsto
  apply Cycles.phase_speed (hz.of_le (by simp)) hne hB (K.phase_smooth_at i hx h) hb hd
  filter_upwards [hb₀.eventually h] with r hr'
  rw [hr'.2.2.1,hw]
  exact (ha r).2.2.2.2.2.1


end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
