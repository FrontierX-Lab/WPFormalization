import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSideMask
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSideField
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleEndpointFlux
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryHeightStrict
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxTest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAnglePhysicalExact
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCompactBarrier

/-! Invariant tests on an annulus bounded by two positive moment levels. -/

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


open RingFlux
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Cₛ" => TestField (Y₀) K.strip
local notation "Pₛ" => AngleField (Y₀) K.strip

variable (H : Height (stable_succ hr))

theorem compact_barrier_nonzero (R : ℝ) (l : b₀) :
    ∀ᶠ j in atTop, ∀ y ∈ ((V₀).piece l).realSupport, y ∈ interior hr (i₀ l) →
      H.value (i₀ l) y ≤ R → K.barrier j (i₀ l) y ≠ 0 := by
  let i := i₀ l
  let P := fun L : Set V => ∀ᶠ j in atTop, ∀ y ∈ L, y ∈ interior hr i →
    H.value i y ≤ R → K.barrier j i y ≠ 0
  change P _
  apply ((V₀).piece l).compactReal.induction_on (p := P)
  · exact Eventually.of_forall fun _ _ h => (Set.notMem_empty _ h).elim
  · exact fun _ _ hst ht => ht.mono fun _ h y hy => h y (hst hy)
  · intro L T hL hT
    filter_upwards [hL, hT] with j hl ht y hy
    exact hy.elim (hl y) (ht y)
  intro y hy
  have hy' : y ∈ (Y₀).chart i := ((V₀).piece l).inside hy
  by_cases hi : y ∈ interior hr i
  · have hh : Tendsto (fun v => K.barrier v i y) atTop (𝓝 1) :=
      K.shield_limit shieldSize_limit (fun v => (shieldSize_bounds v).1) i y
    obtain ⟨v, hv⟩ := (hh.eventually_ne one_ne_zero).exists
    have he : ∀ᶠ z in 𝓝 y, K.barrier v i z ≠ 0 :=
      (K.shield_regular (shieldSize_bounds v).1
        ((shieldSize_bounds v).2.trans (by norm_num)) i hi).1.continuousAt.eventually_ne hv
    refine ⟨_, mem_nhdsWithin_of_mem_nhds he, ?_⟩
    have ht : Tendsto (fun j => 2 * shieldSize j) atTop (𝓝 0) := by
      simpa using shieldSize_limit.const_mul 2
    filter_upwards [ht.eventually (gt_mem_nhds (shieldSize_bounds v).1)]
      with j hj z hz hz' _
    exact ((K.side_nested hz' hj.le).resolve_right hz).trans_ne one_ne_zero
  have hd := small_diverges hr H i y hy' hi (R + 1)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds hd, ?_⟩
  exact Eventually.of_forall fun j z hz hz' h => (not_lt_of_ge (hz hz') (by linarith)).elim

theorem full_barrier_nonzero (R : ℝ) :
    ∀ᶠ j in atTop, ∀ i, ∀ y ∈ interior hr i, H.value i y ≤ R → K.barrier j i y ≠ 0 := by
  filter_upwards [eventually_all.mpr (K.compact_barrier_nonzero H R)] with j h i y hy hm
  have hy' : c₁ y ∈ (source hr i).coordinates.domain := hy.1
  obtain ⟨l, u, _⟩ := (V₀).covers i _ hy'
  let v := (V₀).piece l
  let e := branchArrow S₀ i v hy' (toFibre S₀ hy' v.inside u)
  have he : y ∈ (Y₀).overlap e := e.branch.center
  have hw : (Y₀).arrow e y ∈ v.realSupport := by
    change c₁ ((Y₀).arrow e y) ∈ v.support
    have hz : (Y₀).arrow e y = c₂ u.1.val := congrArg (c₂) e.branch.maps_center
    rw [hz, ContinuousLinearEquiv.apply_symm_apply]
    exact u.1.property
  have hv := (interior_on_arrow hr e y he).mp hy
  exact (K.shield_change _ e y he hy).trans_ne
    (h l _ hw hv ((small_height hr H e y he hy).symm.trans_le hm))

theorem barrier_plateau (R : ℝ) :
    ∀ᶠ j in atTop, ∀ i, ∀ y ∈ interior hr i, H.value i y ≤ R →
      K.barrier j i y = 1 ∧ fderiv ℝ (K.barrier j i) y = 0 := by
  obtain ⟨v, hv⟩ := (K.full_barrier_nonzero H R).exists
  have ht : Tendsto (fun j => 2 * shieldSize j) atTop (𝓝 0) := by
    simpa using shieldSize_limit.const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds (shieldSize_bounds v).1)] with j hj i y hy hm
  exact ⟨(K.side_nested hy hj.le).resolve_right (hv i y hy hm),
    (K.nested hy hj.le).resolve_right fun h => hv i y hy hm h.self_of_nhds⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
