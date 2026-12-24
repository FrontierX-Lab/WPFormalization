import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldSample
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldSlot
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOrderLocal

/-! Approximate contraction at a collision with any continuous compact background. -/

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



local notation "H" l:max y:max => spinEnergy K.N (i₀ l) (K.coreRadius (i₀ l)) y
local notation "J" v:max => SmoothCurves.rotation d₀ v

def foldGapAt (P : J₀ → V → Alt d₀ 2) (ε : ℝ) (l : b₀) (j : ℕ) (y : V) :=
  let i := i₀ l
  ((V₀).normalized S₀ l).realWeight y *
    orderGap (Ω₁ i y + P i y) (-(localized hr t ε).curvature.val i y)
      (collisionAngular hr t ε i y) (fderiv ℝ (K.moment i) y) j

set_option maxHeartbeats 2200000 in
-- Keep the common annular energy and all weighted coefficients in the same chart.
theorem fold_gap_local (P : J₀ → V → Alt d₀ 2)
    (hc : ∀ i, ContinuousOn (P i) ((Y₀).chart i))
     (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (ε : ℝ) (l : b₀) (j : ℕ) (hj : j < d₀) (N : ℕ)
    (hx : x ∈ (Y₀).chart (i₀ l)) (hz : (sectionAt hr t).coord (i₀ l) x = 0) :
    ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ᶠ y in 𝓝 x, y ∈ K.compactCore l → y ∈ interior hr (i₀ l) →
        0 < K.moment (i₀ l) y → K.moment (i₀ l) y < δ →
          ‖K.foldGapAt P ε l j y‖ ≤ K.moment (i₀ l) y ^ (N + 2) * b y := by
  let i := i₀ l
  let w := ((V₀).normalized S₀ l).realWeight
  let T := fun y => -(localized hr t ε).curvature.val i y
  let R := max ‖T x‖ ‖P i x‖ + 1
  let W := ‖w x‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hW : 0 < W := by unfold W; positivity
  have ht : ContinuousAt T x :=
    (((localized hr t ε).curvature.property.1 i).continuousOn.continuousAt
      (((Y₀).chartOpen i).mem_nhds hx)).neg
  have hw : ContinuousAt w x := ((V₀).normalized S₀ l).smoothReal.continuous.continuousAt
  obtain ⟨Y,δ,C,D,hδ,hC,hD,hall⟩ :=
    Surface.Realizable.waist_local_power hr i hx t K hK hN hz ε (2 * N + 6)
  obtain ⟨B,hB,hpole⟩ := K.waist_angular_energy hN ε hx hz
  obtain ⟨bS,hiS,hS,hslot⟩ := K.fold_power hN l (j - 1)
    ((Nat.sub_le _ _).trans_lt hj) N (sq_nonneg C) hB hR.le
  obtain ⟨bD,hiD,hD',hgap⟩ := K.fold_power hN l j hj N
    (show 0 ≤ 2 * D + 2 * (R * C) ^ 2 by positivity) hB hR.le
  let b := fun y => C * ‖w y * orderVolume (Ω₁ i y + P i y) (T y) j‖ +
    W * (((j : ℝ) + 1) * bD y + (j : ℝ) * bS y)
  have hq := K.fold_integrable P (fun k z => -(localized hr t ε).curvature.val k z)
    hc (fun k => ((localized hr t ε).curvature.property.1 k).continuousOn.neg) l j
  have hbi : Integrable b := (hq.norm.const_mul C).add
    (((hiD.const_mul ((j : ℝ) + 1)).add (hiS.const_mul (j : ℝ))).const_mul W)
  have hb (y : V) : 0 ≤ b y := by
    have := hS y
    have hp := hD' y
    unfold b
    positivity
  refine ⟨min δ (a / 2),b,lt_min hδ (half_pos K.positive),hbi,hb,?_⟩
  filter_upwards [hall,hpole,hw.norm.eventually (gt_mem_nhds (show ‖w x‖ < W from lt_add_one _)),
    ht.norm.eventually (gt_mem_nhds (show ‖T x‖ < R from
      (le_max_left ..).trans_lt (lt_add_one _))),
    ((hc i).continuousAt (((Y₀).chartOpen i).mem_nhds hx)).norm.eventually
      (gt_mem_nhds (show ‖P i x‖ < R from (le_max_right ..).trans_lt (lt_add_one _)))]
    with y hy hθ hw' ht' hp'
  intro hy' hi hm hsmall
  let m := K.moment i y
  have hu : m ≤ 1 := (pairMoment_bounds 0 t.succ (K.projection i y)).2
  have hmem : y ∈ K.compactCore l ∩ smoothOpen hr₁ (i₀ l) :=
    ⟨hy',((select hr).choose i).inside hi.1,hi.2.2⟩
  obtain ⟨_,hY,hβ,hcap,hζ⟩ := hy ⟨hi,(lt_min_iff.mp hsmall).2⟩ (lt_min_iff.mp hsmall).1
  have hβ' := hθ hi (by
    rw [(K.core_germ hi.1).eq_of_nhds]
    exact (show (ρ₀) i y ≤ 1 / 2 from hy'.2).trans (by norm_num))
  have he := hβ.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hm.le hu (show N + 2 ≤ 2 * N + 6 by omega)) hC.le)
  refine orderGap_bound _ _ _ _ (Y y) j hw'.le he ?_ ?_
  · refine hgap y hmem (P i y) (T y) _ _ hm hp'.le ht'.le hβ' ?_
    intro u
    have hv := (energy_control hmem.2 (hN.1 _ _ hmem.2) (K.coreRadius i)).1 u
    refine fold_slot _ _ _ _ _ hm hu hp'.le hY (hv.trans (le_max_left ..)) ((hζ u).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [K.N.curvature_apply (i₀ l) hmem.2]
    exact (mass_axis hmem.2 (hN.1 _ _ hmem.2) (Annuli.normal (K.coreRadius (i₀ l)) y) u).2.2.2.trans
      (le_max_left ..)
  refine hslot y hmem (P i y) (T y) _ _ hm hp'.le ht'.le hβ' ?_
  intro u
  have hv := ((capSlot (T y) (Y y)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hcap (norm_nonneg _))
  rw [← sq_abs,← Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
  rw [mul_pow,mul_pow,← pow_mul]
  have hmass := (energy_control hmem.2 (hN.1 _ _ hmem.2) (K.coreRadius (i₀ l))).1 u
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm.le hu (by omega)) (sq_nonneg _))
    (hmass.trans (le_max_left ..)) (sq_nonneg _) (by positivity)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
