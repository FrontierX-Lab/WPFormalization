import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcTurnAngles

/-! The original area of a physical red strip is the difference of its
endpoint angular coordinates, with both ideal endpoints allowed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation

/-- The angular coordinate of an abscissa on the actual physical circle.
At the two ideal endpoints this evaluates to `-π/2` and `π/2`. -/
def redArcAbscissaAngle (c R x : ℝ) : ℝ := Real.pi/2 - Real.arccos ((x-c)/R)

theorem redArcAbscissaAngle_endpoint_left (c R : ℝ) (hR : 0 < R) :
    redArcAbscissaAngle c R (c-R) = -(Real.pi/2) := by
  rw [redArcAbscissaAngle,show c-R-c = -R by ring,neg_div,div_self hR.ne',Real.arccos_neg_one]
  ring

theorem redArcAbscissaAngle_endpoint_right (c R : ℝ) (hR : 0 < R) :
    redArcAbscissaAngle c R (c+R) = Real.pi/2 := by
  rw [redArcAbscissaAngle,add_sub_cancel_left,div_self hR.ne',Real.arccos_one,sub_zero]

/-- At a finite endpoint, the angular area coordinate equals the actual
arctangent used in the physical three-corner transition. -/
theorem redArcEndpointAngle_eq_abscissa (c R : ℝ) (hR : 0 < R) (z : ℍ)
    (hz : (z.re-c)^2+z.im^2 = R^2) :
    redArcEndpointAngle c z = redArcAbscissaAngle c R z.re := by
  let u := (z.re-c)/z.im
  have hSQ : 1+u^2 = (R/z.im)^2 := by
    dsimp only [u]
    field_simp [z.im_pos.ne']
    nlinarith only [hz]
  have hRt : Real.sqrt (1+u^2) = R/z.im := by
    rw [hSQ,Real.sqrt_sq (div_nonneg hR.le z.im_pos.le)]
  have hSin : Real.sin (Real.arctan u) = (z.re-c)/R := by
    rw [Real.sin_arctan,hRt]
    dsimp only [u]
    field_simp [z.im_pos.ne',hR.ne']
  have hA := Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan u).le
    (Real.arctan_lt_pi_div_two u).le
  rw [hSin] at hA
  change Real.arctan u = Real.pi/2 - Real.arccos ((z.re-c)/R)
  rw [←hA,Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- The exact red-circle strip area with the concrete endpoint angles.
This is the original physical red-arc integral with its endpoints read
back from the actual abscissa interval. -/
theorem developedAbove_volume_of_physical_arc_endpoint_angles
    (M : SL(2,ℝ)) (hM : M 1 0 ≠ 0)
    (f : ℝ → ℝ) (u v : ℝ) (huv : u < v) (hPos : ∀ x ∈ Ioo u v, 0 < f x)
    (hArc : ∀ x ∈ Ioo u v, (M 1 0*x+M 1 1)^2+(M 1 0*f x)^2 = 1) :
    let c := redArcPhysicalCenter M
    let R := 1/|M 1 0|
    ∀ d : ℝ, volume (developedAbove f (Ioo u v) d) =
      ENNReal.ofReal (Real.exp (-d)) *
        ENNReal.ofReal (redArcAbscissaAngle c R v-redArcAbscissaAngle c R u) := by
  intro c R d
  have hR : 0 < R := one_div_pos.mpr (abs_pos.mpr hM)
  obtain ⟨α,β,hα,hαβ,hβ,hWin,_,hVol⟩ :=
    developedAbove_volume_of_physical_arc_circle M hM f u v huv hPos hArc
  have hc : -(M 1 1)/(M 1 0) = c := neg_div _ _
  rw [hc] at hWin
  change Ioo (c+R*Real.cos β) (c+R*Real.cos α) = Ioo u v at hWin
  have hN : (Ioo (c+R*Real.cos β) (c+R*Real.cos α)).Nonempty :=
    hWin.symm ▸ nonempty_Ioo.mpr huv
  have hUV' := nonempty_Ioo.mp hN
  have hLeft := (Ioo_subset_Ioo_iff hUV').mp hWin.le
  have hRight := (Ioo_subset_Ioo_iff huv).mp hWin.symm.le
  have hu : c+R*Real.cos β = u := le_antisymm hRight.1 hLeft.1
  have hv : c+R*Real.cos α = v := le_antisymm hLeft.2 hRight.2
  have hBeta : Real.arccos ((u-c)/R) = β := by
    have he : (u-c)/R = Real.cos β := by
      apply (div_eq_iff hR.ne').mpr
      linarith only [hu,mul_comm R (Real.cos β)]
    rw [he,Real.arccos_cos (hα.trans hαβ) hβ]
  have hAlpha : Real.arccos ((v-c)/R) = α := by
    have he : (v-c)/R = Real.cos α := by
      apply (div_eq_iff hR.ne').mpr
      linarith only [hv,mul_comm R (Real.cos α)]
    rw [he,Real.arccos_cos hα (hαβ.trans hβ)]
  rw [hVol d,redArcAbscissaAngle,redArcAbscissaAngle,hAlpha,hBeta,
    show Real.pi/2-α-(Real.pi/2-β) = β-α by ring]

/-- The normalized original full-area mass of a proven red-circle strip
in the actual width-one period is its angular mass divided by the
area of the same original surface. -/
theorem finiteOrigin_actual_red_arc_exact_endpoint_probability
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (M : SL(2,ℝ))
    (hM : M 1 0 ≠ 0) (u v : ℝ) (huv : u < v) (hIn : Ioo u v ⊆ Ico (0:ℝ) 1) :
    let R := F.realize t
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let Λ := finiteCofiniteGroup F t
    let f := originRedHeight Γ P
    let c := redArcPhysicalCenter M
    let ρ := 1/|M 1 0|
    (∀ x ∈ Ioo u v, 0 < f x) →
    (∀ x ∈ Ioo u v, (M 1 0*x+M 1 1)^2+(M 1 0*f x)^2 = 1) →
    fullAreaUpstairsKernel Λ {z | P⁻¹ • finiteOriginLift F (t,z) ∈ developedAbove f (Ioo u v) 0} =
      (area Λ.val univ)⁻¹ *
        ENNReal.ofReal (redArcAbscissaAngle c ρ v-redArcAbscissaAngle c ρ u) := by
  intro R Γ P Λ f c ρ hPos hArc
  rw [finiteOrigin_actual_fullArea_developed_window_probability F t (Ioo u v) measurableSet_Ioo hIn 0 le_rfl]
  have h := developedAbove_volume_of_physical_arc_endpoint_angles M hM f u v huv hPos hArc 0
  rw [show volume (developedAbove f (Ioo u v) 0) = _ from h]
  simp [Λ,c,ρ]

end WP.V5.Brownian.BC
