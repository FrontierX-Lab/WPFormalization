import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerPhysical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleTraceEstimate

/-! The angular discrepancy is a sum of regular terms and small multiples of patch differentials. -/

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

local notation "C" => Fin (Exists.choose (finite hr))

local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)


variable (S : K.PatchList)

open Physical.Weak.RingFlux

variable {i : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}

theorem power_angle_trace (hx : x ∈ K.unitRegion S i) (k : ℕ) (ε : ℝ) (v : V) :
    K.powerAngle S k i x ![v] - collisionAngular hr t ε i x ![v] =
      (1 - K.barrier k i x) * (K.connection i x ![v] - collisionAngular hr t ε i x ![v]) -
        K.globalShift S i x * fderiv ℝ (K.barrier k i) x v +
      K.barrier k i x * ((∑ l, ∑ p ∈ S l,
        K.traceRemainder p ε (K.globalShift S i x) i x v) / K.weightTotal S i x) := by
  have hb : DifferentiableAt ℝ (K.barrier k i) x := ((K.shield_regular (shieldSize_bounds k).1
    ((shieldSize_bounds k).2.trans (by norm_num)) _ hx.1).1.differentiableAt one_ne_zero)
  have hg := (K.globalShift_smooth S hx).differentiableAt one_ne_zero
  have he : Weak.df (K.annularShift S k i) x ![v] =
      K.barrier k i x * fderiv ℝ (K.globalShift S i) x v +
      K.globalShift S i x * fderiv ℝ (K.barrier k i) x v := by
    change fderiv ℝ (K.barrier k i * K.globalShift S i) x v = _
    rw [(hb.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
    rfl
  rw [← K.unit_remainder S hx, mul_div_cancel_left₀ _ hx.2, powerAngle,
    ContinuousAlternatingMap.sub_apply, he, innerAngle, blendOne, unitRemainder,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

local notation "s₀" e:max => OpenSmoothChartArrows.source (Y₀) e
local notation "t₀" e:max => OpenSmoothChartArrows.target (Y₀) e
local notation "a₀" e:max => OpenSmoothChartArrows.arrow (Y₀) e
local notation "d₁" e:max x:max => fderiv ℝ (a₀ e) x

theorem power_trace_active (hK : ActualReflection hr₁ K.J) (hS : K.FullBand S)
    {u : ℝ} (hu : 0 < u) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (i : J₀) (x : V), x ∈ interior hr i →
      fderiv ℝ (K.radialCut δ i) x ≠ 0 →
      x ∈ K.unitRegion S i ∧ ∀ ε l, ∀ p ∈ S l,
      ∃ (J : Type) (_ : Fintype J) (e : J → Arrow S₀) (c : J → ℝ),
        (∀ r, s₀ (e r) = i ∧ t₀ (e r) = i₀ l ∧ x ∈ (Y₀).overlap (e r) ∧
          (a₀ (e r)) x ∈ p.domain ∧ (a₀ (e r)) x ∈ interior hr (i₀ l) ∧ |c r| < u) ∧
        ∀ v, K.traceRemainder p ε (K.globalShift S i x) i x v =
          ∑ r, (K.regularAngle p ε ((a₀ (e r)) x) ((d₁ (e r) x) v) +
            c r * fderiv ℝ p.weight ((a₀ (e r)) x) ((d₁ (e r) x) v)) := by
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ l, ∀ p ∈ S l, ∀ y ∈ p.domain,
      y ∈ interior hr (i₀ l) → K.moment (i₀ l) y < r → 0 < K.weightTotal S (i₀ l) y →
        |K.globalShift S (i₀ l) y - p.shift y| < u :=
    eventually_all.mpr fun l => (eventually_all_finset (S l)).mpr fun p hp =>
      K.absolute_shift hK p (hS.1 l p hp) S hS.1 hu
  obtain ⟨r,hp,hc⟩ := hS.2
  have ha := K.positive
  obtain ⟨b, ⟨hv, hb⟩, hl⟩ := ((hs.and self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show 0 < min r (a / 4) by positivity)))).exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hl
  filter_upwards [K.radial_active hb h₂.le] with δ hd i x hx hn
  have hm := hd _ _ hx hn
  have hw := (hc _ _ hx (hm.trans h₁)).1
  have hw' : 0 < K.weightTotal S i x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun p _ => K.trace_nonneg p i x) hw.2.symm
  refine ⟨hw, ?_⟩
  intro ε l p h
  obtain ⟨J,hJ,e,he,ht⟩ := K.trace_remainder p hx ε (K.globalShift S i x)
  refine ⟨J,hJ,e,fun r => K.globalShift S i x - p.shift ((a₀ (e r)) x),?_,ht⟩
  intro z
  obtain ⟨hf,hg,ho,hp',hi⟩ := he z
  refine ⟨hf,hg,ho,hp',hi,?_⟩
  subst i
  have hm' := K.moment_change (e z) x ho hx
  have hw'' := K.weightTotal_change S (e z) ho
  have hh := K.globalShift_change S (e z) ho
  rw [hg] at hm' hw'' hh
  rw [hh]
  exact hv l p h _ hp' hi (hm'.symm.trans_lt hm) (hw'.trans_eq hw'')

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
