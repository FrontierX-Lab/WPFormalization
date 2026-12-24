import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistBandCost

/-! A single integrable bound near every collision, uniform in the shrinking band. -/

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

set_option maxHeartbeats 2500000 in
-- Combine all five estimates on the same band with its actual trace partition.
theorem waist_band_domination (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (ε : ℝ) (l : b₀) (hx : x ∈ (Y₀).chart (i₀ l))
    (hz : (sectionAt hr t).coord (i₀ l) x = 0) :
    ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ᶠ y in 𝓝 x, y ∈ interior hr (i₀ l) → ∀ s : ℝ, 0 < s → s < δ →
        ‖K.bandDefect ε s l y‖ ≤ b y := by
  let i := i₀ l
  let w := ((V₀).normalized S₀ l).realWeight
  let T := fun y => -(localized hr t ε).curvature.val i y
  let R := ‖T x‖ + 1
  let W := ‖w x‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hW : 0 < W := by unfold W; positivity
  have ht : ContinuousAt T x :=
    (((localized hr t ε).curvature.property.1 i).continuousOn.continuousAt
      (((Y₀).chartOpen i).mem_nhds hx)).neg
  have hw : ContinuousAt w x := ((V₀).normalized S₀ l).smoothReal.continuous.continuousAt
  have hρ : ContinuousAt ((ρ₀) i) x :=
    ((W₀ t).smooth_sq (sectionAt hr t) i).continuousOn.continuousAt
      (((Y₀).chartOpen i).mem_nhds hx)
  have hρ₀ : (ρ₀) i x < 1 / 2 := by
    simp [i,Collision.Weight.squared,hz]
  obtain ⟨Y,δ,C,D,hδ,hC,hD,hall⟩ :=
    Surface.Realizable.waist_local_power hr i hx t K hK hN hz ε 6
  obtain ⟨B,hB,hpole⟩ := K.waist_angular_energy hN ε hx hz
  have hd : 1 < d₀ := by
    have hk := K.stable
    unfold WP.dimension
    omega
  obtain ⟨bS,hiS,hS,hslot⟩ := K.waist_slot_majorant hN l hB C
  obtain ⟨b₁,hi₁,h₁,hmix₁⟩ := K.waist_mixed_majorant hN l 1 hd hD.le hB hR.le
  obtain ⟨b₀',hi₀,h₀,hmix₀⟩ :=
    K.waist_mixed_majorant hN l 0 (Nat.zero_lt_of_lt hd) hD.le hB hR.le
  obtain ⟨A,hA,hcost⟩ := waist_rise_cost
  let b := fun y => A * C * ‖K.baseDensity (fun _ => 1) l y‖ +
    A * C * ‖K.heightCapCoeff 0 ε l y‖ +
    W * (A * bS y + (A * b₀' y + 2 * (A * b₁ y)))
  have hbi : Integrable b := by
    have hbase := K.base_integrable (f := fun _ => 1) continuous_const l
    exact ((hbase.norm.const_mul (A * C)).add
      ((K.height_cap_coeff_integrable 0 ε l).norm.const_mul (A * C))).add
      (((hiS.const_mul A).add ((hi₀.const_mul A).add ((hi₁.const_mul A).const_mul 2))).const_mul W)
  have hb (y : V) : 0 ≤ b y := by
    have := hS y
    have hp := h₀ y
    have hq := h₁ y
    unfold b
    positivity
  refine ⟨min δ (a / 2) / 3,b,div_pos (lt_min hδ (half_pos K.positive)) (by norm_num),hbi,hb,?_⟩
  filter_upwards [hall,hpole,hw.norm.eventually (gt_mem_nhds (show ‖w x‖ < W from lt_add_one _)),
    ht.norm.eventually (gt_mem_nhds (show ‖T x‖ < R from lt_add_one _)),
    hρ.eventually (gt_mem_nhds hρ₀)] with y hy hθ hw' ht' hρ'
  intro hi s hs' hsδ
  let m := K.moment i y
  by_cases hrange : m ∈ Set.Ioo (s / 2) (3 * s)
  · have hm : 0 < m := (half_pos hs').trans hrange.1
    have hm' : m < min δ (a / 2) :=
      hrange.2.trans ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mp hsδ)
    have hu : m ≤ 1 := (pairMoment_bounds 0 t.succ (K.projection i y)).2
    obtain ⟨_,_,hβ,hcap,hgap⟩ := hy ⟨hi,(lt_min_iff.mp hm').2⟩ (lt_min_iff.mp hm').1
    obtain ⟨hf,hg⟩ := hcost s m hs' hrange
    have hf' : ‖deriv (rise s) m‖ * m ^ 2 ≤ A :=
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one hm.le hu (by norm_num : 2 ≠ 0))
        (norm_nonneg _)).trans hf
    rw [K.spin_decomposition ε s l y (Y y)]
    by_cases hv : w y = 0
    · change ‖w y * _‖ ≤ b y
      rw [hv,zero_mul,norm_zero]
      exact hb y
    have hmem : y ∈ K.compactCore l ∩ smoothOpen hr₁ (i₀ l) :=
      ⟨⟨((V₀).normalized S₀ l).supportReal hv,hρ'.le⟩,
        ((select hr).choose i).inside hi.1,hi.2.2⟩
    have hβ' := hθ hi (by rw [(K.core_germ hi.1).eq_of_nhds]; exact hρ'.le.trans (by norm_num))
    have hslot' := hslot y hmem _ _ hm hβ' (hcap.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm.le hu (by norm_num : 3 ≤ 6)) hC.le))
    have hβ'' := hβ.trans (show C * m ^ 6 ≤ m ^ 2 * C from by
      rw [mul_comm (m ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm.le hu (by norm_num)) hC.le)
    unfold b
    rw [K.height_cap_coeff_zero,baseDensity,one_mul]
    exact waist_band_cost hm hw'.le hβ'' hf' hg hslot'
      (hmix₀ y hmem _ _ _ hm ht'.le hβ' hgap)
      (hmix₁ y hmem _ _ _ hm ht'.le hβ' hgap)
  rw [K.band_defect_off ε hs' l y hrange,norm_zero]
  exact hb y

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
