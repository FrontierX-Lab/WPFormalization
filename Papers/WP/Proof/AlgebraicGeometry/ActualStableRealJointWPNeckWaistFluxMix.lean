import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxLocal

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

variable (S : K.PatchList) (k : ℕ) (u : K.LocalMix S k)

theorem local_confined : K.Confined k (K.mixDelta S k u) := by
  intro i y hy
  rcases u.support i y hy with h | h
  · exact .inl (K.local_delta_off S k u h)
  exact .inr h.2

theorem local_change : K.LocalChange (K.mixDelta S k u) := by
  intro i y hy hn
  rcases u.support i y hy with h | ⟨hh, _⟩
  · exact .inl (K.local_delta_off S k u h).1
  by_cases hu : u.value.val i y = 0
  · left
    simp only [mixDelta, localAngleDelta, hu, zero_smul]
  right
  intro τ hQ
  obtain ⟨w, ht, hT, hw⟩ := K.regular_turn i hy.1.2 hn
    (hy.2.trans (half_lt_self K.positive))
  have he : τ = w := by
    exact vector_unique _ hn fun v => (hQ v).trans (hw v).symm
  subst w
  obtain ⟨hβ, hB⟩ := K.unit_direction S hy hh.2 hn hQ
  have hv : (K.unitAngle S i y - K.connection i y) ![τ] = 0 := by
    rw [ContinuousAlternatingMap.sub_apply, hβ, ht, sub_self]
  refine ⟨?_, fderiv ℝ (u.value.val i) y τ / u.value.val i y, ?_⟩
  · dsimp only [mixDelta, localAngleDelta]
    rw [ContinuousAlternatingMap.smul_apply, hv, smul_zero]
  intro v
  have ha : (0 : Fin 2).removeNth ![τ, v] = ![v] := by funext r; fin_cases r; rfl
  have hz : (1 : Fin 2).removeNth ![τ, v] = ![τ] := by funext r; fin_cases r; rfl
  have hb : (K.unitBend S i y - K.bending i y) ![τ, v] = 0 := by
    rw [ContinuousAlternatingMap.sub_apply, hB, hT, sub_self]
  dsimp only [mixDelta, localBendDelta, localAngleDelta]
  rw [ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, hb, smul_zero, add_zero,
    realModelOneWedge_apply, Fin.sum_univ_two, ContinuousAlternatingMap.smul_apply]
  simp only [smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ _ hu]
  simp [ha, hz, hv]

theorem mix_shell_exact (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    {s : ℝ} (hs : 0 < s) (hu : 2 * s < a / 4) :
    (∀ l, Integrable (K.bandShell k s (K.physicalPhase.add (K.mixDelta S k u)) l)) ∧
    (∑ l, ∫ x, K.bandShell k s (K.physicalPhase.add (K.mixDelta S k u)) l x) =
      K.sectionIntegral k :=
  K.band_shell_exact hK hT k hs hu _ (K.local_change S k u) (K.local_confined S k u)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
