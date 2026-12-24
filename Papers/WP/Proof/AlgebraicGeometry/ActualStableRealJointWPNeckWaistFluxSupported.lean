import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxMix
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAnglePhysicalExact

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

def radialField (δ : ℝ) : Cₛ where
  val := K.radialCut δ
  regular _ _ h := (K.radial_smooth δ h.1.1).of_le (by simp)
  change e y hy _ := K.radial_change δ e y hy

variable (S : K.PatchList) {k j : ℕ} {b : ℝ}

def supportedMix (f : Cₛ) (hk : 2 * shieldSize k ≤ shieldSize j)
    (hb : 0 < b) (hu : 2 * b < a / 8)
    (hc : ∀ i, ∀ x ∈ K.strip i, K.moment i x ≤ 2 * b → x ∈ K.unitRegion S i) :
    K.LocalMix S k where
  value :=
    { val i y := f.val i y * K.blendWeight j b i y
      regular i y hy := (f.regular i y hy).mul (K.blend_smooth j b hy)
      change := by
        intro e y hy hm
        rw [f.change e y hy hm, K.blend_change j b e y hy hm.1] }
  support := by
    intro i y hy
    by_cases h : K.moment i y ≤ 2 * b
    · rcases K.nested hy.1 hk with h₁ | h₁
      · exact .inr ⟨hc _ _ hy h, h.trans_lt hu, h₁⟩
      left
      filter_upwards [h₁] with z hz
      simp only [blendWeight, hz, Pi.zero_apply, mul_zero]
    left
    filter_upwards [(K.strip_smooth i hy).continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge h))] with z hz
    simp only [blendWeight, rise_right hb (le_of_lt hz), sub_self, zero_mul, mul_zero,
      Pi.zero_apply]

theorem arbitrary_mix_exact (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (v w : ℕ), 2 * shieldSize v ≤ shieldSize w →
    ∀ f : Cₛ, ∃ u : K.LocalMix S v, (∀ i y, u.value.val i y = f.val i y * K.blendWeight w c i y) ∧
      ∀ s : ℝ, 0 < s → 2 * s < a / 4 →
      (∀ l, Integrable (K.bandShell v s (K.physicalPhase.add (K.mixDelta S v u)) l)) ∧
      (∑ l, ∫ x, K.bandShell v s (K.physicalPhase.add (K.mixDelta S v u)) l x) =
        K.sectionIntegral v := by
  obtain ⟨r, hr', h⟩ := hS.2
  have hp := K.positive
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < min (r / 2) (a / 16) by positivity))]
    with c hc hc' v w hv f
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hc'
  have he (i : J₀) (y : V) (hy : y ∈ K.strip i) (hm : K.moment i y ≤ 2 * c) :
      y ∈ K.unitRegion S i := (h i y hy.1 (by linarith)).1
  let u := K.supportedMix S f hv hc (by linarith) he
  exact ⟨u, fun _ _ => rfl, fun _ hs hu => K.mix_shell_exact S v u hK hT hs hu⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
