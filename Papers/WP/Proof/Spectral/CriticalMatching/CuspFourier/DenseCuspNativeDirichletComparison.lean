import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyInfimum
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletCheeger
import Papers.WP.Proof.Spectral.ActualSmoothL2.Support

/-! The original Appendix R.2 Dirichlet comparison on the actual compact
core of the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CyclicMetric WP.V5.Local.ConformalWitness.AnchoredHull
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CoherentLift

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance nativeR2LiftDiscrete : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance nativeR2LiftFree : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

local notation "Q" => OrbitSurface l.group
local notation "π" => OrbitSurface.projection l.group
local notation "P" => (Measure.hausdorffMeasure 1 : Measure Q)
local notation "A" => OrbitSurface.area l.group

/-- The filled domain comparison against the original physical penalized
infimum. Both hull estimates use the very same connected competitor. -/
theorem actual_r2_native_dirichlet_domain_ratio
    (hFin : A univ ≠ ⊤) (β : ℝ) (hβ : 0 < β) (D : Set Q) (x : ℍ)
    (hx : π x ∈ D) (hD : IsOpen D) (hConn : IsConnected D)
    (hK : IsCompact (closure D)) (hSmooth : HasNativeSmoothBoundary l.group D)
    (hCore : closure D ⊆ deepParabolicTruncation l.group (circumferenceDepth β)) :
    let H := nativeGeodesicPenaltyInfimum l.group β
    ENNReal.ofReal (H / (1 + H)) ≤ P (frontier D) / A D := by
  let H := nativeGeodesicPenaltyInfimum l.group β
  let p := P (frontier D)
  let a := A D
  have hH : 0 ≤ H := native_geodesic_penalty_infimum_nonneg l.group β hβ.le
  have haFin : a ≠ ⊤ := ne_top_of_le_ne_top hFin (measure_mono (subset_univ D))
  let : (OrbitSurface.area l.group).IsOpenPosMeasure := WP.V5.Spectral.ActualSmoothL2.actual_area_open_positive l.group
  have haPos : 0 < a := hD.measure_pos A ⟨π x, hx⟩
  by_cases hpFin : p = ⊤
  · change _ ≤ p / a
    rw [hpFin, ENNReal.top_div_of_ne_top haFin]
    exact le_top
  have hDivFin : p / a ≠ ⊤ := by
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top hpFin (by simpa using haPos.ne')
  change ENNReal.ofReal (H / (1 + H)) ≤ p / a
  apply (ENNReal.ofReal_le_iff_le_toReal hDivFin).mpr
  rw [ENNReal.toReal_div]
  have ha : 0 < a.toReal := ENNReal.toReal_pos haPos.ne' haFin
  have hp : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + H) ha).mpr
  by_cases hCyclic : IsCyclic (componentGroup l.group D x)
  · have hAP : a ≤ p := original_core_elementary_domain_area_le_perimeter l.group
      D x hx hD hConn hK hSmooth hCyclic
    have hap := ENNReal.toReal_mono hpFin hAP
    have hMul := mul_le_mul_of_nonneg_left hap hH
    nlinarith only [hMul, hp]
  · obtain ⟨R, hArea, hPerimeter⟩ :=
      actual_r2_domain_geodesic_competitor Γ l β hβ D x hx hD hConn hK hSmooth hCore hCyclic
    let aR := A R.region
    let pR := P (frontier R.region)
    let k := β * (R.cusps : ℝ)
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have haRFin : aR ≠ ⊤ := ne_top_of_le_ne_top hFin (measure_mono (subset_univ _))
    have hpRFin : pR ≠ ⊤ := ne_top_of_le_ne_top hpFin
      ((le_add_right (le_refl pR)).trans hPerimeter)
    have hAreaReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨haRFin, hpFin⟩) hArea
    rw [ENNReal.toReal_add haRFin hpFin] at hAreaReal
    have hPerimeterReal := ENNReal.toReal_mono hpFin hPerimeter
    rw [ENNReal.toReal_add hpRFin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hk] at hPerimeterReal
    have hHratio := native_geodesic_penalty_infimum_le_region l.group β hβ.le R
    change H ≤ (pR.toReal + k) / aR.toReal at hHratio
    have hHmul : H * aR.toReal ≤ pR.toReal + k := by
      rcases (ENNReal.toReal_nonneg (a := aR)).eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact add_nonneg ENNReal.toReal_nonneg hk
      · exact (le_div_iff₀ h).mp hHratio
    have hAreaMul := mul_le_mul_of_nonneg_left hAreaReal hH
    nlinarith only [hHmul, hPerimeterReal, hAreaMul]

/-- The first inequality at Appendix R lines 101 and 127, with its exact
Dirichlet and physical-geodesic infima on the same quotient. -/
theorem original_core_dirichlet_cheeger_ge_native_penalty
    (hFin : A univ ≠ ⊤) (β : ℝ) (hβ : 0 < β) (hDepth : circumferenceDepth β < 1 / 4) :
    let M := deepParabolicTruncation l.group (circumferenceDepth β)
    let H := nativeGeodesicPenaltyInfimum l.group β
    ENNReal.ofReal (H / (1 + H)) ≤ originalCoreDirichletCheeger l.group M := by
  let M := deepParabolicTruncation l.group (circumferenceDepth β)
  let H := nativeGeodesicPenaltyInfimum l.group β
  change ENNReal.ofReal (H / (1 + H)) ≤ originalCoreDirichletCheeger l.group M
  rw [original_core_dirichlet_cheeger_no_compact_exterior l.group hFin _ (depth_pos hβ) hDepth]
  refine le_iInf fun D => le_iInf fun h => ?_
  obtain ⟨⟨hD, ⟨p,hp⟩, hSub, hSmooth⟩, hConn, _⟩ := h
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective l.group p
  have hM := isCompact_deepParabolicTruncation l.group hFin _ (depth_pos hβ)
  have hCore : closure D ⊆ M := hSub.trans interior_subset
  exact actual_r2_native_dirichlet_domain_ratio Γ l hFin β hβ D x hp hD hConn
    (hM.of_isClosed_subset isClosed_closure hCore) hSmooth hCore

private theorem native_r2_normalization {H : ℝ} (hH : 0 ≤ H) :
    min 1 (H ^ 2) / 16 ≤ (H / (1 + H)) ^ 2 / 4 := by
  by_cases h : H ≤ 1
  · have hl : H / 2 ≤ H / (1 + H) :=
      (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left h hH])
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ H / 2) hl 2
    calc
      _ ≤ H ^ 2 / 16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ ≤ _ := by nlinarith only [hsq]
  · have hl : (1 : ℝ) / 2 ≤ H / (1 + H) :=
      (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith only [le_of_not_ge h])
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hl 2
    calc
      _ ≤ (1 : ℝ) / 16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ ≤ _ := by nlinarith only [hsq]

/-- Formula (R.2) for the actual original quotient and true same-core
Dirichlet Laplacian. The sole explicitly supplied result is the separate
classical all-Dirichlet Cheeger estimate on that precise operator. -/
theorem original_cusp_zero_ge_native_geodesic_penalty
    (hClassical : CompactCoreDirichletCheegerInput) : ∃ c : ℝ, 0 < c ∧ ∀
    {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n),
    let _ : DiscreteTopology C.lift.group := C.discrete
    let _ : IsCancelSMul C.lift.group ℍ := C.free
    OrbitSurface.area C.lift.group univ ≠ ⊤ → ∀ b : ℝ, 0 < b →
      b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    ENNReal.ofReal (c * min 1 (nativeGeodesicPenaltyInfimum C.lift.group (b / 2) ^ 2)) ≤
      eta C.atlas b := by
  obtain ⟨c, hc, hCut⟩ := original_cusp_zero_dirichlet_truncation hClassical
  refine ⟨c / 16, by positivity, ?_⟩
  intro G n C
  dsimp only
  let := C.discrete
  let := C.free
  let : IsCancelSMul (Deck G) ℍ := native_free_of_torsionFree (Deck G) G.property.2
  intro hFin b hb hSmall
  let hG := ActualOperator.closedDifferentialGraph_singleValued C.lift.group
  let β := b / 2
  let H := nativeGeodesicPenaltyInfimum C.lift.group β
  let hD := originalCoreDirichletCheeger C.lift.group
    (deepParabolicTruncation C.lift.group (circumferenceDepth β))
  have hβ : 0 < β := half_pos hb
  have hDepth : circumferenceDepth β < 1 / 4 := by
    have hbExp : b ≤ b * Real.exp 1 := le_mul_of_one_le_right hb.le (Real.one_le_exp (by norm_num))
    apply Real.sinh_lt_sinh.mp
    change Real.sinh (Real.arsinh ((b / 2) / 2)) < _
    rw [Real.sinh_arsinh]
    linarith
  have hBound : ENNReal.ofReal (H / (1 + H)) ≤ hD :=
    original_core_dirichlet_cheeger_ge_native_penalty (Deck G) C.lift hFin β hβ hDepth
  have hH : 0 ≤ H := native_geodesic_penalty_infimum_nonneg C.lift.group β hβ.le
  have hNorm : ENNReal.ofReal (min 1 (H ^ 2) / 16) ≤ hD ^ 2 / 4 := by
    refine (ENNReal.ofReal_le_ofReal (native_r2_normalization hH)).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_pow (by positivity)]
    have h4 : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
    rw [h4]
    gcongr
  have hOne : ENNReal.ofReal (min 1 (H ^ 2) / 16) ≤ 1 := by
    have ht : min 1 (H ^ 2) / 16 ≤ 1 / 16 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have ht' : min 1 (H ^ 2) / 16 ≤ (1 : ℝ) := ht.trans (by norm_num)
    simpa using ENNReal.ofReal_le_ofReal ht'
  obtain ⟨_, _, _, _, _, hRaw⟩ := hCut C hFin b hb hSmall hG
  change ENNReal.ofReal (c / 16 * min 1 (H ^ 2)) ≤ _
  rw [show c / 16 * min 1 (H ^ 2) = c * (min 1 (H ^ 2) / 16) by ring,
    ENNReal.ofReal_mul hc.le]
  exact (mul_le_mul_of_nonneg_left (le_min hOne hNorm) (show 0 ≤ ENNReal.ofReal c from zero_le)).trans hRaw

end WP.V5.Stage1.DenseCuspZero
