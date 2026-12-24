import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossEnergy

/-! A local integrable envelope for the transverse moment flux of the outer collision. -/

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




local notation "J" v:max => SmoothCurves.rotation d₀ v

set_option maxHeartbeats 1800000 in
-- Control all covectors for both consecutive degrees using one outer chart energy.
theorem cross_bend_local (hN : GoodPotential hr₁ K.N) (ε : ℝ) (l : b₀) (j : ℕ)
    (hj : j < d₀) (N : ℕ) (D : ℝ) {C F : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hx : x ∈ (Y₀).chart (i₀ l)) :
    let i := i₀ l
    let w := ((V₀).normalized S₀ l).realWeight
    let T := fun y => -(localized hr t ε).curvature.val i y
    let β := collisionAngular hr t ε i
    ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ᶠ y in 𝓝 x, y ∈ interior hr i →
        let Q := Ω₁ i y
        ∀ (m : ℝ) (Y : V) (ξ : V →L[ℝ] ℝ),
          0 < m → m ≤ K.moment i y →
          ‖β y ![Y]‖ ≤ C * m ^ (N + 2) → ‖Y‖ ≤ D * m ^ (N + 3) →
          (∀ u, ((ξ + capSlot Q Y) u) ^ 2 ≤ F * m ^ (2 * N + 6) * Q ![u,J u]) →
          ‖w y * bendCoeff Q (T y) (β y) ξ j‖ ≤ m ^ (N + 2) * b y := by
  intro i w T β
  let R := ‖T x‖ + 1
  let W := ‖w x‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hW : 0 < W := by unfold W; positivity
  have ht : ContinuousAt T x :=
    (((localized hr t ε).curvature.property.1 i).continuousOn.continuousAt
      (((Y₀).chartOpen i).mem_nhds hx)).neg
  have hw : ContinuousAt w x := ((V₀).normalized S₀ l).smoothReal.continuous.continuousAt
  obtain ⟨ρ,B,hB,hM,hpole⟩ := K.cross_spin hN ε hx
  obtain ⟨bS,hiS,hS,hslot⟩ := K.cross_energy hN (j - 1)
    ((Nat.sub_le _ _).trans_lt hj) N (sq_nonneg (R * D)) hB hR.le hM
  obtain ⟨bD,hiD,hD',hgap⟩ := K.cross_energy hN j hj N hF hB hR.le hM
  let b := fun y => C * ‖w y * orderVolume (Ω₁ i y) (T y) j‖ +
    W * (((j : ℝ) + 1) * bD y + (j : ℝ) * bS y)
  have hbi : Integrable b := ((K.order_volume_integrable ε l j hj).norm.const_mul C).add
    (((hiD.const_mul ((j : ℝ) + 1)).add (hiS.const_mul (j : ℝ))).const_mul W)
  have hb (y : V) : 0 ≤ b y := by
    have := hS y
    have hp := hD' y
    unfold b
    positivity
  refine ⟨b,hbi,hb,?_⟩
  filter_upwards [hgap,hslot,hpole,hw.norm.eventually (gt_mem_nhds (show ‖w x‖ < W
    from lt_add_one _)),ht.norm.eventually (gt_mem_nhds (show ‖T x‖ < R from lt_add_one _))]
    with y hζ hs hβ hw' ht'
  intro hi Q m Y ξ hm hm' he hy hz
  have hmem : y ∈ smoothOpen hr₁ i := ⟨((select hr).choose i).inside hi.1,hi.2.2⟩
  have hp (u : V) : (m * ‖β y ![u]‖) ^ 2 ≤ B * spinEnergy K.N i ρ y u :=
    (pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hm' (norm_nonneg _)) 2).trans (hβ hi u)
  refine crossCoeff_bound _ _ _ _ Y j hw'.le he ?_ ?_
  · refine hζ hmem m (T y) _ _ hm ht'.le hp (fun u => (hz u).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Q
    rw [K.N.curvature_apply i hmem]
    exact (mass_axis hmem (hN.1 _ _ hmem) (Annuli.normal ρ y) u).2.2.2.trans
      (le_max_left ..)
  refine hs hmem m (T y) _ _ hm ht'.le hp ?_
  intro u
  have he' := (T y).le_opNorm ![Y,u]
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at he'
  have hv : ‖capSlot (T y) Y u‖ ≤ R * D * m ^ (N + 3) * ‖u‖ := by
    rw [cap_slot_apply]
    refine he'.trans ?_
    rw [mul_assoc _ _ ‖u‖,mul_assoc R,← mul_assoc D]
    exact mul_le_mul ht'.le (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
      (by positivity) hR.le
  rw [← sq_abs,← Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
  rw [mul_pow,mul_pow,← pow_mul,show (N + 3) * 2 = 2 * N + 6 by omega]
  exact mul_le_mul_of_nonneg_left
    (((energy_control hmem (hN.1 _ _ hmem) ρ).1 u).trans (le_max_left ..)) (by positivity)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
