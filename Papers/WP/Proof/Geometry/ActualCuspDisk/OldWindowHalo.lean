import Papers.WP.Proof.Geometry.ActualCuspDisk.ShallowRoot
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Factor
import Papers.WP.Proof.Geometry.ActualIdealTruncation

/-! A visible original cap has its entire physical seam and a stock-width
band inside one computably enlarged old observation from a shallow root. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.CuspDisk
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.ModifiedArea WP.V5.Task2.CriticalMoving

/-- One entire period of every height in the retained logarithmic band
lies inside the same enlarged old observation. The estimate only needs
the physical period, the shallow bound and the visible anchor. -/
theorem old_window_has_lift_of_normalized_cap_band
    (G : Subgroup SL(2,ℝ)) [DiscreteTopology G]
    (P₀ : SL(2,ℝ)) (g : G) (o z : ℍ) {τ W η : ℝ}
    (hRoot : ((((g : SL(2,ℝ)) * P₀)⁻¹) • o).im ≤ uniformHeight normInnerCut * Real.exp τ)
    (hz : dist z o ≤ W)
    (hVisible : uniformHeight normInnerCut ≤ ((((g : SL(2,ℝ)) * P₀)⁻¹) • z).im)
    (y θ : ℝ) (hy : 0 < y)
    (hPeriod : Function.Periodic (fun θ : ℝ =>
      OrbitSurface.projection G (P₀ • Cusps.upperPoint θ ⟨y,hy⟩)) 1)
    (hyBand : |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η) :
    ∃ x : ℍ, OrbitSurface.projection G x = OrbitSurface.projection G (P₀ • Cusps.upperPoint θ ⟨y,hy⟩) ∧
      ((((g : SL(2,ℝ)) * P₀)⁻¹) • x).im = y ∧
      dist x o ≤ 2*W + τ + η + capCircumference * Real.exp η := by
  let P := (g : SL(2,ℝ)) * P₀
  let w := P⁻¹ • z
  let y₀ := uniformHeight normInnerCut
  have hy₀ : 0 < y₀ := uniform_height_pos _ normInnerCut_pos
  have hLog := Real.log_le_log (P⁻¹ • o).im_pos hRoot
  rw [Real.log_mul hy₀.ne' (Real.exp_pos τ).ne',Real.log_exp] at hLog
  have hMoved : dist (Real.log w.im) (Real.log (P⁻¹ • o).im) ≤ W :=
    (UpperHalfPlane.dist_log_im_le (P⁻¹ • z) (P⁻¹ • o)).trans
      (by simpa only [(isometry_smul ℍ P⁻¹).dist_eq] using hz)
  rw [Real.dist_eq] at hMoved
  have hDepth : Real.log w.im - Real.log y₀ ≤ τ + W := by
    have hh := (abs_le.mp hMoved).2
    change Real.log w.im - Real.log (P⁻¹ • o).im ≤ W at hh
    linarith
  have hDepthNonneg : 0 ≤ Real.log w.im - Real.log y₀ :=
    sub_nonneg.mpr (Real.log_le_log hy₀ hVisible)
  have hVertical : |Real.log w.im - Real.log y| ≤ τ + W + η := by
    obtain ⟨hYlow,hYhigh⟩ := abs_le.mp hyBand
    apply abs_le.mpr
    constructor <;> linarith [dist_nonneg.trans hz]
  let t := Int.fract (θ - w.re)
  let u : ℍ := Cusps.upperPoint w.re ⟨y,hy⟩
  let v : ℍ := Cusps.upperPoint (w.re + t) ⟨y,hy⟩
  have hv : v = t +ᵥ u := by
    apply UpperHalfPlane.ext_re_im
    · simp [v,u,Cusps.upperPoint,UpperHalfPlane.vadd_re,add_comm]
    · simp [v,u,Cusps.upperPoint,UpperHalfPlane.vadd_im]
  have hUV : dist u v ≤ capCircumference * Real.exp η := by
    have ht0 : 0 ≤ t := Int.fract_nonneg _
    have ht1 : t < 1 := Int.fract_lt_one _
    have huIm : u.im = y := by
      change ((w.re : ℂ) + (y : ℂ) * Complex.I).im = y
      simp
    rw [hv,horizontal_displacement,abs_of_nonneg ht0,huIm]
    have hAs : Real.arsinh (t/(2*y)) ≤ t/(2*y) := by
      apply (Real.arsinh_le_arsinh).mpr _ |>.trans_eq (Real.arsinh_sinh _)
      exact Real.self_le_sinh_iff.mpr (by positivity)
    have hSmall : 2 * Real.arsinh (t/(2*y)) ≤ 1/y := by
      have hDiv := div_le_div_of_nonneg_right ht1.le (by positivity : 0 ≤ 2*y)
      have hu : 2 * (1/(2*y)) = 1/y := by field_simp
      linarith
    apply hSmall.trans
    have hExp : Real.exp (-η) * y₀ ≤ y := by
      have hY := Real.exp_le_exp.mpr ((abs_le.mp hyBand).1 : -η ≤ Real.log y - Real.log y₀)
      have hA : Real.exp (-η) ≤ y / y₀ := by
        rwa [Real.exp_sub,Real.exp_log hy,Real.exp_log hy₀] at hY
      exact (le_div_iff₀ hy₀).mp hA
    have hInv := one_div_le_one_div_of_le (mul_pos (Real.exp_pos _) hy₀) hExp
    rw [Real.exp_neg] at hInv
    exact hInv.trans_eq (by
      change 1 / ((Real.exp η)⁻¹ * y₀) = capCircumference * Real.exp η
      have hProd := capCircumference_height
      change capCircumference * y₀ = 1 at hProd
      field_simp [hy₀.ne', (Real.exp_pos η).ne']
      nlinarith [congrArg (fun x : ℝ => x * Real.exp η) hProd])
  have hWU : dist w u ≤ τ + W + η := by
    have huRe : w.re = u.re := by
      change w.re = ((w.re : ℂ) + (y : ℂ) * Complex.I).re
      simp
    have huIm : u.im = y := by
      change ((w.re : ℂ) + (y : ℂ) * Complex.I).im = y
      simp
    rw [UpperHalfPlane.dist_of_re_eq huRe,Real.dist_eq,huIm]
    exact hVertical
  have hVProj : OrbitSurface.projection G (P • v) =
      OrbitSurface.projection G (P₀ • Cusps.upperPoint θ ⟨y,hy⟩) := by
    rw [show P • v = g • (P₀ • v) from mul_smul (g : SL(2,ℝ)) (P₀) v,
      OrbitSurface.projection_smul]
    have he : w.re + t = θ - (Int.floor (θ-w.re) : ℝ) := by
      have h (a b c : ℝ) : a + (b - a - c) = b - c := by ring
      exact h w.re θ _
    let f (x : ℝ) := Cusps.horocyclePoint G (P₀) x ⟨y,hy⟩
    have hf : Function.Periodic f 1 := hPeriod
    change f (w.re+t) = f θ
    rw [he]
    simpa only [mul_one] using (hf.sub_int_mul_eq (x := θ) (Int.floor (θ-w.re)))
  have hZ : P • w = z := smul_inv_smul _ _
  refine ⟨P • v,hVProj,?_,?_⟩
  · change (P⁻¹ • (P • v)).im = y
    rw [inv_smul_smul]
    change (((w.re+t : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y
    simp
  · have hTotal := dist_triangle4 o z (P • u) (P • v)
    rw [← hZ, (isometry_smul ℍ P).dist_eq w u, (isometry_smul ℍ P).dist_eq u v] at hTotal
    rw [hZ,dist_comm o z,dist_comm o (P • v)] at hTotal
    linarith

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance haloDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance haloFree : IsCancelSMul C.lift.group ℍ := C.free

theorem old_root_height_in_label_frame (o : ℍ) (τ : ℝ)
    (ho : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (j : Fin C.atlas.count) (g : C.lift.group) :
    ((((g : SL(2,ℝ)) * C.atlas.scaling j)⁻¹) • o).im ≤
      uniformHeight normInnerCut * Real.exp τ := by
  rw [← root_depth_height]
  by_contra! h
  let z : ℍ := (g : SL(2,ℝ))⁻¹ • o
  have hz : uniformHeight (rootDepthParameter τ) < ((C.atlas.scaling j)⁻¹ • z).im := by
    simpa only [z,mul_inv_rev,mul_smul] using h
  have hReg : z ∈ displacementRegion (C.atlas.generator j) (rootDepthParameter τ) := by
    apply (mem_displacementRegion_iff_actual_height (C.atlas.scaling j) (C.atlas.generator j)
      1 (rootDepthParameter τ) (root_depth_parameter_pos τ) (generator_signed_frame C j) z).mpr
    simpa only [actualHorocycleHeight,abs_one,uniformHeight] using hz
  apply ho
  apply mem_iUnion.mpr
  refine ⟨j,?_⟩
  rw [uniform_tail_range]
  exact ⟨z,hReg,OrbitSurface.projection_smul C.lift.group g⁻¹ o⟩

/-- A cap encountered at old distance at most `W` from a shallow root has
all angular points within every logarithmic distance `η` of its seam in
the explicitly enlarged old window. The last term bounds one full
period at the lowest height of the band. -/
theorem old_window_has_lift_of_cap_seam_band
    (o z : ℍ) {τ W η : ℝ}
    (ho : OrbitSurface.projection C.lift.group o ∈ rootDepthCore C τ)
    (hz : dist z o ≤ W) (j : Fin C.atlas.count) (g : C.lift.group)
    (hVisible : uniformHeight normInnerCut ≤
      ((((g : SL(2,ℝ)) * C.atlas.scaling j)⁻¹) • z).im)
    (y θ : ℝ) (hy : 0 < y)
    (hyBand : |Real.log y - Real.log (uniformHeight normInnerCut)| ≤ η) :
    ∃ x : ℍ, OrbitSurface.projection C.lift.group x = OrbitSurface.projection C.lift.group
      (C.atlas.scaling j • Cusps.upperPoint θ ⟨y,hy⟩) ∧
      ((((g : SL(2,ℝ)) * C.atlas.scaling j)⁻¹) • x).im = y ∧
      dist x o ≤ 2*W + τ + η + capCircumference * Real.exp η :=
  old_window_has_lift_of_normalized_cap_band C.lift.group (C.atlas.scaling j) g o z
    (old_root_height_in_label_frame C o τ ho j g) hz hVisible y θ hy
    (fun x => C.atlas.periodOne j x ⟨y,hy⟩) hyBand

end WP.V5.Spectral.CuspDisk
