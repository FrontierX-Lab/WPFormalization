import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossSpin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossCoeff

/-! Estimate each mixed coefficient with the faster moment on the inner annulus. -/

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




private theorem cross_bend_smul {k : ℕ} (hk : k < d₀) (Q T : Alt d₀ 2) (β : Alt d₀ 1)
    (ξ : V →L[ℝ] ℝ) (c : ℝ) :
    bendCoeff Q T β (c • ξ) k = c * bendCoeff Q T β ξ k := by
  simp only [← probe_flux zero_lt_one Q T β _ hk,flux_smul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring


set_option maxHeartbeats 980000 in
-- Combine the local spin mass, rescaled alternating probe and integrable indicator.
theorem cross_energy (hN : GoodPotential hr₁ K.N) (k : ℕ) (hk : k < d₀)
    (N : ℕ) {F B R : ℝ} (hF : 0 ≤ F) (hB : 0 ≤ B) (hR : 0 ≤ R)
    {ρ : V → ℝ} (hM : ∀ r : ℝ, 0 ≤ r → SpinMajorant K.N i ρ x r) :
    ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ᶠ y in 𝓝 x, y ∈ smoothOpen hr₁ i →
        let H := spinEnergy K.N i ρ y
        ∀ (m : ℝ) (T : Alt d₀ 2) (β : Alt d₀ 1) (ζ : V →L[ℝ] ℝ), 0 < m → ‖T‖ ≤ R →
          (∀ u, (m * ‖β ![u]‖) ^ 2 ≤ B * H u) →
          (∀ u, (ζ u) ^ 2 ≤ F * m ^ (2 * N + 6) * H u) →
          ‖bendCoeff (Ω₁ i y) T β ζ k‖ ≤ m ^ (N + 2) * b y := by
  obtain ⟨b,U,ho,hp,hi,hd⟩ := hM (1 + R + (F + B)) (by positivity)
  let S := U ∩ smoothOpen hr₁ i
  let G := S.indicator (fun y => ‖b y‖)
  have hi' : Integrable G :=
    (integrable_indicator_iff (ho.inter (smooth_open hr₁ i)).measurableSet).mpr hi.norm
  have hg (y : V) : 0 ≤ G y := Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  let c := ∑ j : Fin d₀, ‖probeWeight 1 k j‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨fun y => c * G y,hi'.const_mul c,fun y => mul_nonneg hc (hg y),?_⟩
  filter_upwards [ho.mem_nhds hp] with y hy hys
  intro H m T β ζ hm ht hβ hζ
  have hf (u : V) : (((m ^ N)⁻¹ • ζ) u) ^ 2 ≤ F * m ^ 6 * H u := by
    rw [_root_.smul_apply,smul_eq_mul,mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity)]
    refine (hζ u).trans_eq ?_
    rw [pow_add,mul_comm 2 N,pow_mul]
    ring
  have he := energy_control hys (hN.1 _ _ hys) ρ
  have hu (u : V) : ‖u‖ ^ 2 ≤ H u := (he.1 u).trans (le_max_left ..)
  have hnn := fun u => (sq_nonneg _).trans (hu u)
  have hq : Controlled H 1 (Ω₁ i y) := by
    intro u v
    exact (he.2.2 u v).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_max_left ..) (le_max_left ..)) zero_le_one)
  have hh : ‖bendCoeff (Ω₁ i y) T β ((m ^ N)⁻¹ • ζ) k‖ ≤ m ^ 2 * (c * G y) := by
    refine waist_mixed_probe hm hβ hf _ _ ?_ hk
    intro a₀ ha P hP
    unfold G
    rw [Set.indicator_of_mem (show y ∈ S from ⟨hy,hys⟩)]
    refine (hd y ⟨hy,hys⟩ _ _ _ (hq.mono hnn (by linarith)) ?_
      (hP.mono hnn (by linarith))).trans (le_abs_self _)
    refine ((Controlled.bounded hu ht).smul a₀).mono hnn ?_
    rw [Real.norm_of_nonneg ha.1]
    exact (mul_le_of_le_one_left hR ha.2).trans (by linarith)
  rw [cross_bend_smul hk,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (m ^ N)⁻¹),
    inv_mul_le_iff₀ (by positivity)] at hh
  rw [pow_add,mul_assoc]
  exact hh

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
