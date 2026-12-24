import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendMask
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendPatchFlux

/-! Use the same physical annulus and barrier in every positive sample. -/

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


def sharedRead (S : K.PatchList) : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ a → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k,
    K.masked (K.sharedFlux S k δ b) (deficit hr t b)

set_option maxHeartbeats 2000000 in
-- Choose the common atlas before rescaling the test and transfer the finite patch cover.
theorem coupled (hr : 2 < 2 * g + n) (hs : 2 < 2 * g + (n - 1)) (t : Fin n)
    {a : ℝ} (ha : 0 < a) (hu : a ≤ (turnRadius / 2) ^ 2 / 2) :
    ∃ K : MeasuredCut hr t a, ActualReflection (stable_succ hr) K.J ∧
      K.atlas.Transverse (stable_succ hr) ∧ GoodPotential (stable_succ hr) K.N ∧
      K.commonSweeps ∧ ∀ S : K.PatchList, K.FullBand S → K.sharedRead S := by
  obtain ⟨L,hL,hT,hN,h⟩ := measured_levels hr hs t ha hu
  refine ⟨L,hL,hT,hN,?_,?_⟩
  · intro b h₁ h₂ f hf hf'
    obtain ⟨M,hp,ht,hn,hm⟩ := h b h₁ h₂
    rw [L.sweep_eq M hp ht hn f]
    exact M.sweep_mass hm (ht.symm ▸ hT) hf hf'
  intro S hS b h₁ h₂
  obtain ⟨M,hp,ht,hn,hm⟩ := h b h₁ h₂
  obtain ⟨U,hU,hf⟩ := L.shared_flux M hp ht hn S hS
  have hM : M.atlas.Transverse (stable_succ hr) := ht.symm ▸ hT
  filter_upwards [M.physical_exact U hm hM hU] with δ hd k
  have hy : Tendsto (fun j => 2 * shieldSize j) atTop (𝓝 0) := by
    simpa using shieldSize_limit.const_mul 2
  have hj := hy.eventually (gt_mem_nhds (shieldSize_bounds k).1)
  rw [← hf k δ]
  unfold masked
  simp_rw [← L.shared_barrier M hp]
  refine ⟨hj.mono fun j h' => (hd k j h'.le).1,?_⟩
  exact (M.section_volume hm hM).congr' (hj.mono fun j h' => (hd k j h'.le).2.symm)

def radialBend (S : K.PatchList) (k : ℕ) (δ : ℝ) (l : C) (y : V) :=
  let i := i₀ l
  let T := K.innerBend S k i y
  ((V₀).normalized S₀ l).realWeight y *
    bendLinear ((Q₁) i y - K.moment i y • T) (K.innerAngle S k i y)
      (fderiv ℝ (K.radialCut δ i) y) T

theorem radial_sample (S : K.PatchList) (hd : 1 < d₀) (k : ℕ) (δ : ℝ) (l : C) (y : V) :
    K.radialBend S k δ l y =
      ∑ i : Fin d₀, probeWeight a 1 i * K.sharedFlux S k δ (positiveNode a i) l y := by
  unfold radialBend sharedFlux
  dsimp only
  rw [← bendCoeff_one,← probe_flux K.positive _ _ _ _ hd,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem radial_read (S : K.PatchList) (hS : K.sharedRead S) (hd : 1 < d₀) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, K.masked (K.radialBend S k δ) (volumeCoeff hr t a 1) := by
  have h := eventually_all.mpr (fun i : Fin d₀ =>
    hS _ (positiveNode_bounds K.positive i).1 (positiveNode_bounds K.positive i).2.2)
  filter_upwards [h] with δ hδ k
  exact K.masked_sum (probeWeight a 1) (fun i : Fin d₀ =>
    K.sharedFlux S k δ (positiveNode a i)) (fun i => deficit hr t (positiveNode a i))
    (fun i => hδ i k) (K.radial_sample S hd k δ)

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
