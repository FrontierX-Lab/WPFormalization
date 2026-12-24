import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerField

/-! Stokes on the open collar for each power of the negative moment. -/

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

def powerStationary (k h : ℕ) (δ z : ℝ) (l : C) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    flux (K.N.metrics.curvature 0 i y + z • K.innerBend S k i y) 0
      (Weak.df (K.powerShift S k h i) y) (fderiv ℝ (K.radialCut δ i) y)

theorem power_stationary_exact (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k j : ℕ, 2 * shieldSize j ≤ shieldSize k →
      ∀ h : ℕ, ∀ z : ℝ,
        Vanishing (fun l y => K.barrier j (i₀ l) y * K.powerStationary S k h δ z l y) := by
  obtain ⟨r,hp,hc⟩ := hS.2
  have ha := K.positive
  let w := min r (a / 4)
  have hw : 0 < w := by unfold w; positivity
  let b := w / 8
  have hb : 0 < b := by unfold b; positivity
  have hrw : w ≤ a / 4 := min_le_right _ _
  have hb' : 4 * b < w := by unfold b; linarith
  have hu : b ≤ a / 4 := by linarith
  have hcw (i : J₀) (x : V) (hx : x ∈ K.strip i) (hm : K.moment i x < w) :=
    (hc i x hx.1 (lt_min_iff.mp hm).1).1
  filter_upwards [self_mem_nhdsWithin, K.radial_band (half_pos hw), K.radial_active hb hu]
    with δ hd hδ hv k j hj h z
  let D := K.collarTest S hK hT j hd (by positivity : 0 < 2 * b)
    (by linarith : 2 * (2 * b) < w) hrw hcw hδ
  let u := K.truncatedField S k h b
  let A := (K.collarClosed S).shifted
    (RingFlux.mul D (constField (Y₀) (K.collar S) z) (K.collarTurn S k 2))
  have ha' (i : J₀) (y : V) :
      A.val i y = K.N.metrics.curvature 0 i y + z • K.innerBend S k i y := by
    simp only [A, ClosedField.shifted, Pi.add_apply, const_bend, collarClosed, collarTurn,
      K.full_turn S k i]
  let M (l : C) (y : V) :=
    (W₁).weight l y * flux (A.val (i₀ l) y) 0 (Weak.df (u.val (i₀ l)) y)
      (fderiv ℝ (K.radialTest S j δ (2 * b) (i₀ l)) y)
  have hz : Vanishing M := by
    have hc' : CompatibleOn (Y₀) (K.collar S) (fun i => Weak.df (u.val i)) := by
      intro e y hy hm
      simp only [Weak.df, u.chain D.open_set e y hy hm ((D.transport e y hy).mp hm)]
      exact ContinuousAlternatingMap.ext fun _ => rfl
    have ht := test_mass (Y₀) (W₁) D.exchange (K.collar S) D.transport A.val
      (fun i => Weak.df (u.val i)) 0 A.regular
      (fun i y hy => Differentials.exact (u.regular i y hy)) A.change hc'
      (fun _ _ _ _ => rfl) D.test.val D.test.regular D.off D.test.change
    simp only [normal, Pi.zero_apply, add_zero, sub_self, mul_zero] at ht
    exact ht
  have he (l : C) : (fun y => K.barrier j (i₀ l) y * K.powerStationary S k h δ z l y)
      =ᵐ[volume] M l := by
    filter_upwards [small_full hr l] with y hy
    have hh : (W₁).weight l y = ((V₀).normalized S₀ l).realWeight y := rfl
    unfold M powerStationary
    rw [hh, ha']
    dsimp only [u, truncatedField]
    by_cases hw' : ((V₀).normalized S₀ l).realWeight y = 0
    · simp only [hw', zero_mul, mul_zero]
    have hi := hy hw'
    by_cases hx : y ∈ K.collar S (i₀ l)
    · rw [K.power_exchange S hK hT hj δ hb hx]
      by_cases h₁ : fderiv ℝ (K.radialCut δ (i₀ l)) y = 0
      · simp only [h₁, flux_zero, mul_zero]
      rw [K.truncated_eq S k h hb hx.1 (hv _ _ hi h₁)]
      exact mul_left_comm _ _ _
    have h : fderiv ℝ (K.radialCut δ (i₀ l)) y = 0 := by
      by_contra hn
      have hm := hv _ _ hi hn
      have hs : y ∈ K.strip (i₀ l) := ⟨hi, hm.trans_le (by linarith)⟩
      exact hx ⟨hs, hcw _ _ hs (hm.trans (by linarith))⟩
    have h₀ : K.radialTest S j δ (2 * b) (i₀ l) =ᶠ[𝓝 y] 0 := D.off _ _ hi.1 hx
    simp only [h, h₀.fderiv_eq, fderiv_zero, Pi.zero_apply, flux_zero, mul_zero]
  refine ⟨fun l => (hz.1 l).congr (he l).symm, ?_⟩
  exact (Finset.sum_congr rfl fun l _ => integral_congr_ae (he l)).trans hz.2

theorem power_stationary_masked (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k h : ℕ, ∀ z : ℝ,
      K.masked (K.powerStationary S k h δ z) 0 := by
  filter_upwards [K.power_stationary_exact S hK hT hS] with δ hd k r z
  have ht : Tendsto (fun j => 2 * shieldSize j) atTop (𝓝 0) := by
    simpa using shieldSize_limit.const_mul 2
  have h := ht.eventually (gt_mem_nhds (shieldSize_bounds k).1)
  exact ⟨h.mono fun j hj => (hd k j hj.le r z).1,
    tendsto_const_nhds.congr' (h.mono fun j hj => (hd k j hj.le r z).2.symm)⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
