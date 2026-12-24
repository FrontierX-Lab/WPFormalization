import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxBandExact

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

variable (S : K.PatchList) (k : ℕ)

structure LocalMix where
  value : Cₛ
  support : ∀ (i : J₀) (x : V), x ∈ K.strip i →
    value.val i =ᶠ[𝓝 x] 0 ∨
    x ∈ K.unitRegion S i ∧ K.moment i x < a / 8 ∧ fderiv ℝ (K.barrier k i) x = 0

variable (u : K.LocalMix S k)

def localAngleDelta (i : J₀) (x : V) :=
  u.value.val i x • (K.unitAngle S i x - K.connection i x)

def localBendDelta (i : J₀) (x : V) :=
  realModelOneWedge (fderiv ℝ (u.value.val i) x) (K.unitAngle S i x - K.connection i x) +
    u.value.val i x • (K.unitBend S i x - K.bending i x)

theorem local_delta_off (hz : u.value.val i =ᶠ[𝓝 x] 0) :
    K.localAngleDelta S k u i x = 0 ∧ K.localBendDelta S k u i x = 0 := by
  simp only [localAngleDelta, localBendDelta, hz.self_of_nhds, Pi.zero_apply, hz.fderiv_eq,
    fderiv_zero, Surgery.one_zero, zero_smul, add_zero, and_self]

theorem local_delta_pair (hx : x ∈ K.strip i) :
    Differentials (K.localAngleDelta S k u i) (K.localBendDelta S k u i) x := by
  rcases u.support i x hx with hz | ⟨hh, _⟩
  · exact Differentials.zero.congr
      (hz.eventually_nhds.mono fun _ hy => (K.local_delta_off S k u hy).1)
      (hz.eventually_nhds.mono fun _ hy => (K.local_delta_off S k u hy).2)
  have hp : Differentials (-K.connection i) (-K.bending i) x := by
    have ht := (K.strip_pair i hx).smul (contDiffAt_const (c := (-1 : ℝ)))
    simpa only [fderiv_const_apply, Surgery.one_zero, zero_add, neg_one_smul, Pi.neg_def] using ht
  have hq := ((K.unit_pair S hh.1 hh.2).add hp).smul (u.value.regular i x hx)
  unfold localAngleDelta localBendDelta
  simpa only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply]
    using hq

def mixDelta : Pₛ where
  angle := K.localAngleDelta S k u
  bend := K.localBendDelta S k u
  pair _ _ := K.local_delta_pair S k u
  angle_change := by
    intro e y hy hm
    have ht := (K.strip_change e y hy).mp hm
    by_cases hs : y ∈ K.unitRegion S ((Y₀).source e)
    · rw [localAngleDelta, localAngleDelta, u.value.change e y hy hm,
        (K.unit_compatible S).1 e y hy hs, K.strip_fields.1 e y hy hm]
      rfl
    have hs' := mt (K.unit_change S e y hy).mpr hs
    have h := (u.support _ _ hm).resolve_right fun h => hs h.1
    have h' := (u.support _ _ ht).resolve_right fun h => hs' h.1
    rw [(K.local_delta_off S k u h).1, (K.local_delta_off S k u h').1]
    rfl
  bend_change := by
    intro e y hy hm
    have ht := (K.strip_change e y hy).mp hm
    by_cases hs : y ∈ K.unitRegion S ((Y₀).source e)
    · rw [localBendDelta, localBendDelta, u.value.change e y hy hm,
        u.value.chain K.strip_open e y hy hm ht, (K.unit_compatible S).1 e y hy hs,
        (K.unit_compatible S).2 e y hy hs, K.strip_fields.1 e y hy hm,
        K.strip_fields.2 e y hy hm]
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.sub_apply, realModelOneWedge_apply]
      rfl
    have hs' := mt (K.unit_change S e y hy).mpr hs
    have h := (u.support _ _ hm).resolve_right fun h => hs h.1
    have h' := (u.support _ _ ht).resolve_right fun h => hs' h.1
    rw [(K.local_delta_off S k u h).2, (K.local_delta_off S k u h').2]
    rfl

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
