import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassWindowBuffer
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassLocalArea

/-! The embedded Euclidean center of the original conformal cusp cap
has the same exact positive area in every original filled sphere. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal

open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspDisk WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal

/-- The original central flat disk lies inside every actual filled cusp.
Its chart is the actual stock center chart. The exact area and a diameter
bound are independent of the original group and the cusp. -/
theorem group_stock_cap_flat_disk_and_diameter :
    ∃ r k D : ℝ, 0 < r ∧ 0 < k ∧ 0 < D ∧
      0 < ENNReal.ofReal k * (volume : Measure ℂ) (ball 0 r) ∧
      ∀ (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
        (c : ParabolicCuspClass G),
        letI : MeasurableSpace (FilledPoint G) := borel _
        let e := centerFilledChart G c
        let U := e.symm '' ball (0 : ℂ) r
        IsOpen U ∧ newPoint G c ∈ U ∧ U ⊆ bufferedClosedCap G normInnerCut c ∧
        e '' U = ball 0 r ∧
        (∀ z ∈ ball (0 : ℂ) r, groupPointCoefficient G (newPoint G c) z = k) ∧
        areaMeasure (groupActualWeight G) U = ENNReal.ofReal k * (volume : Measure ℂ) (ball 0 r) ∧
        letI := groupMetric G
        ∀ x ∈ bufferedClosedCap G normInnerCut c, ∀ y ∈ bufferedClosedCap G normInnerCut c,
          dist x y ≤ D := by
  let r := capRadius * Real.exp (-4 * Real.pi)
  let k := capCircumference^2 / (2*Real.pi)^2 / capRadius^2
  have hr : 0 < r := mul_pos capRadius_positive (Real.exp_pos _)
  have hk : 0 < k := by dsimp [k]; positivity [capRadius_positive, capCircumference_pos]
  have hrc : r ≤ capRadius := mul_le_of_le_one_right capRadius_positive.le
    (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hcR : capRadius < fillRadius := by
    have hratio : 1 < fillRadius / capRadius := by
      rw [stock_radius_ratio, Real.one_lt_exp_iff]
      exact div_pos Real.pi_pos capCircumference_pos
    simpa only [one_mul] using (lt_div_iff₀ capRadius_positive).mp hratio
  obtain ⟨D, hD, hd⟩ := group_closed_cap_radius_uniform
  refine ⟨r, k, 2*D, hr, hk, by positivity, ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr hk).ne' (measure_ball_pos (volume : Measure ℂ) 0 hr).ne', ?_⟩
  intro G hG hFree c
  let : DiscreteTopology G := hG
  let : IsCancelSMul G ℍ := hFree
  let : MeasurableSpace (FilledPoint G) := borel _
  let : BorelSpace (FilledPoint G) := ⟨rfl⟩
  let e := centerFilledChart G c
  let U := e.symm '' ball (0 : ℂ) r
  have hn (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : ‖z‖ < r :=
    (dist_zero_right z) ▸ (mem_ball.mp hz)
  have ht (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : z ∈ e.target := by
    rw [show e.target = _ from centerFilledChart_target G c]
    exact ((hn z hz).trans_le hrc).trans hcR
  have ho : IsOpen U := e.isOpen_image_symm_of_subset_target isOpen_ball ht
  have hs : U ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (ht z hz)
  have hCenter : e.symm 0 = newPoint G c := by
    change (centerFilledChart G c).symm 0 = _
    rw [centerFilledChart_symm_apply G c 0 (by simpa only [norm_zero] using capRadius_positive.trans hcR)]
    simp [centerChart]
  have hCap : U ⊆ bufferedClosedCap G normInnerCut c := by
    rintro _ ⟨z, hz, rfl⟩
    have hzc := (hn z hz).le.trans hrc
    rw [groupClosedCap_eq_range G c]
    refine ⟨⟨z,hzc⟩,?_⟩
    exact (centerFilledChart_symm_apply G c z (hzc.trans_lt hcR)).symm
  have hImage : e '' U = ball 0 r := by
    ext z
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      rwa [e.right_inv (ht y hy)]
    · intro hz
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.right_inv (ht z hz)⟩
  have hFlat (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      groupPointCoefficient G (newPoint G c) z = k := by
    change centerWeight z = k
    have hv : ‖z/(capRadius:ℂ)‖ ≤ Real.exp (-4*Real.pi) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg capRadius_positive.le]
      exact (div_le_iff₀ capRadius_positive).mpr (by
        simpa only [r,mul_comm] using (hn z hz).le)
    rw [centerWeight, diskFactor_flat capCircumference_pos hv]
  refine ⟨ho,⟨0,mem_ball_self hr,hCenter⟩,hCap,hImage,hFlat,?_,?_⟩
  · rw [group_area_apply_chart G (newPoint G c) ho.measurableSet hs]
    change ((volume : Measure ℂ).withDensity _) (e '' U) = _
    rw [hImage,withDensity_apply _ measurableSet_ball,← setLIntegral_const]
    exact setLIntegral_congr_fun measurableSet_ball (fun z hz => congrArg ENNReal.ofReal (hFlat z hz))
  · let := groupMetric G
    intro x hx y hy
    calc
      dist x y ≤ dist (newPoint G c) x + dist (newPoint G c) y := by
        rw [dist_comm (newPoint G c) x]
        exact dist_triangle _ _ _
      _ ≤ 2*D := by
        have h₁ := hd G c x hx
        have h₂ := hd G c y hy
        linarith

end WP.V5.Spectral.ActualFilledNormal
