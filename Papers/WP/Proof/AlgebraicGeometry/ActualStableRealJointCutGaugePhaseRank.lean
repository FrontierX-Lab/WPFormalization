import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhaseRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCuffCommon
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLiftPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCover

/-! A full-rank active chart has a locally unique lift of the normalized twist. -/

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

theorem phase_rank (i : J₀) (hx : x ∈ interior hr i) (hn : liouville (Ω₁ i x) ≠ 0)
    (hxτ : ∀ z, (Ω₁ i x) ![τ, z] = -fderiv ℝ (K.moment i) x z)
    (ha : K.moment i x < turnRadius ^ 2 / 2) :
    (∃ Z ∈ 𝓝 x, Set.InjOn (K.projection i) Z) ∧
    ∃ c : ℝ → V, c 0 = x ∧ HasDerivAt c τ 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ m : X₁, π₁ m = K.projection i x →
        π₁ ((T₁ t) r m) = K.projection i (c r) := by
  obtain ⟨m,hm,he⟩ := chart_lift hr K.waist K.J K.O K.plots i x hx.2
  have h₀ : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y) := he
  have hg : K.moment i =ᶠ[𝓝 x] (fun y => pairMoment 0 t.succ (π₁ (m y))) :=
    h₀.mono fun _ h => congrArg (pairMoment 0 t.succ) h
  rw [hg.self_of_nhds] at ha
  obtain ⟨D,k,⟨F⟩,hk,hl⟩ := active_frame hr₁ K.stable (Fin.succ_ne_zero t).symm (m x) ha
  obtain ⟨A,hc,hb⟩ := K.marked_plots i hx.2 hm h₀ 1 D F
  have hv : (mv 1) ∘ m = m := funext fun _ => (C₁).action.one_smul _
  rw [hv] at hc hb
  constructor
  · let f := coords A ∘ m
    have hd := cuff_rank A hc _ hb hn
    let L := (LinearMap.equivOfDetNeZero (fderiv ℝ f x).toLinearMap hd).toContinuousLinearEquiv
    have hf : HasStrictFDerivAt f (L : V →L[ℝ] V) x := hc.hasStrictFDerivAt one_ne_zero
    obtain ⟨e,hy,he'⟩ := (marked_cover hr t).isLocalHomeomorphOn (m x) ha
    have hh := (represented_plot hr hm).1.eventually (e.open_source.eventually_mem hy)
    refine ⟨{y | hf.localInverse f L x (f y) = y ∧ m y ∈ e.source ∧
      K.projection i y = π₁ (m y)},hf.eventually_left_inverse.and (hh.and h₀),?_⟩
    intro y hy' z hz' h
    have hm' : m y = m z := by
      apply e.injOn hy'.2.1 hz'.2.1
      rw [← he']
      exact hy'.2.2.symm.trans (h.trans hz'.2.2)
    exact hy'.1.symm.trans ((congrArg (hf.localInverse f L x)
      (congrArg (coords A) hm')).trans hz'.1)
  obtain ⟨u,c,hz,hd,ht,hd'⟩ := lift_pair hr₁ K.stable hk A hl hc _ hb hn
  have hτ : τ = u := by
    apply vector_unique _ hn
    intro z
    rw [hxτ,hg.fderiv_eq,hd']
  subst u
  refine ⟨c,hz,hd,?_⟩
  have hh : Tendsto c (𝓝 0) (𝓝 x) := by simpa only [hz] using hd.continuousAt.tendsto
  filter_upwards [ht,hh.eventually h₀] with r hr' hr'' z h
  rw [hr'',hr']
  exact active_congr hr K.stable t (h.trans h₀.self_of_nhds) r


end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
