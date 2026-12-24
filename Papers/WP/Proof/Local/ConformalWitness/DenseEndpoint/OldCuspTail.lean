import Papers.WP.Proof.Geometry.ActualUniformCusps.Bands
import Papers.WP.Proof.Geometry.ActualCuspArea

/-! The actual old-area exceptional root mass in Appendix N.2 is
exponentially small in the original horocyclic depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.DenseEndpoint

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps

/-- The original cutoff moved a distance `τ` into the same cusp,
specified by the displacement threshold that gives that literal height. -/
def cuspCutAtDepth (b τ : ℝ) : ℝ := Real.arsinh (Real.sinh b * Real.exp (-τ))

theorem cuspCutAtDepth_pos {b : ℝ} (hb : 0 < b) (τ : ℝ) :
    0 < cuspCutAtDepth b τ :=
  Real.arsinh_pos_iff.mpr (mul_pos (Real.sinh_pos_iff.mpr hb) (Real.exp_pos _))

theorem cuspCutAtDepth_le {b τ : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ) :
    cuspCutAtDepth b τ ≤ b := by
  apply Real.sinh_le_sinh.mp
  rw [cuspCutAtDepth,Real.sinh_arsinh]
  exact mul_le_of_le_one_right (Real.sinh_pos_iff.mpr hb).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ))

theorem uniformHeight_cuspCutAtDepth (b τ : ℝ) :
    uniformHeight (cuspCutAtDepth b τ) = uniformHeight b * Real.exp τ := by
  rw [uniformHeight,cuspCutAtDepth,Real.sinh_arsinh,Real.exp_neg,uniformHeight]
  by_cases h : Real.sinh b = 0
  · simp [h]
  · field_simp [h,Real.exp_ne_zero]

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Union of the original area-root exceptional cusp tails, at the
literal depth `τ` in the original atlas. -/
def oldDeepCuspTails (b : ℝ) (hb : 0 < b) (τ : ℝ) : Set (OrbitSurface C.lift.group) :=
  ⋃ j : Fin C.atlas.count, range (uniformTail C j (cuspCutAtDepth b τ) (cuspCutAtDepth_pos hb τ))

theorem old_deep_cusp_tails_open (b : ℝ) (hb : 0 < b) (τ : ℝ) :
    IsOpen (oldDeepCuspTails C b hb τ) := by
  unfold oldDeepCuspTails
  exact isOpen_iUnion fun j => uniform_tail_range_open C j _ _

/-- Exact old area of all deep original cusp tails. The underlying
period-one atlas and disjointness are the original source's. -/
theorem old_deep_cusp_tails_area
    (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1/4) (τ : ℝ) (hτ : 0 ≤ τ) :
    OrbitSurface.area C.lift.group (oldDeepCuspTails C b hb τ) =
      ENNReal.ofReal ((n : ℝ)*(2*Real.sinh b)*Real.exp (-τ)) := by
  let e := cuspCutAtDepth b τ
  have he : 0 < e := cuspCutAtDepth_pos hb τ
  have he' : e ≤ 1/4 := (cuspCutAtDepth_le hb hτ).trans hb'
  let T (j : Fin C.atlas.count) := range (uniformTail C j e he)
  have hArea (j : Fin C.atlas.count) :
      OrbitSurface.area C.lift.group (T j) = ENNReal.ofReal (2*Real.sinh e) := by
    dsimp only [T]
    rw [uniform_tail_range]
    exact area_projected_parabolic_horoball C.lift.group (C.atlas.generator j)
      (generator_primitive C j).1 (generator_abs_trace C j) (generator_primitive C j).2 e he he'
  have hCount : C.atlas.count = n := by simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  change OrbitSurface.area C.lift.group (⋃ j, T j) = _
  calc
    _ = ∑' j, OrbitSurface.area C.lift.group (T j) :=
      measure_iUnion (fun i j h => uniform_tails_disjoint C e he he' i j h)
        (fun j => (uniform_tail_range_open C j e he).measurableSet)
    _ = ∑' _j : Fin C.atlas.count, ENNReal.ofReal (2*Real.sinh e) := tsum_congr hArea
    _ = _ := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hCount,nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      dsimp only [e,cuspCutAtDepth]
      rw [Real.sinh_arsinh]
      congr 1
      ring

/-- The area-rooted old WP sphere has a depth-tail probability bounded
by the paper's uniform exponential rate. The input total area is the
actual genus-zero Gauss–Bonnet normalization. -/
theorem old_area_root_deep_cusp_tail_le
    (b : ℝ) (hb : 0 < b) (hb' : b ≤ 1/4) (τ : ℝ) (hτ : 0 ≤ τ) (hn : 3 ≤ n)
    (hArea : OrbitSurface.area C.lift.group univ =
      ENNReal.ofReal (2*Real.pi*((n : ℝ)-2))) :
    (OrbitSurface.area C.lift.group univ)⁻¹ *
      OrbitSurface.area C.lift.group (oldDeepCuspTails C b hb τ) ≤
      ENNReal.ofReal ((3 * (2*Real.sinh b)/(2*Real.pi))*Real.exp (-τ)) := by
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hSub : 0 < (n : ℝ)-2 := by linarith only [hn']
  have hP : 0 < 2*Real.pi := by positivity
  have hS : 0 ≤ 2*Real.sinh b := by
    exact mul_nonneg (by norm_num) (Real.sinh_pos_iff.mpr hb).le
  have hTot : 0 ≤ 2*Real.pi*((n : ℝ)-2) := (mul_pos hP hSub).le
  rw [hArea,old_deep_cusp_tails_area C b hb hb' τ hτ,
    ← ENNReal.ofReal_inv_of_pos (mul_pos hP hSub),← ENNReal.ofReal_mul (inv_nonneg.mpr hTot)]
  apply ENNReal.ofReal_le_ofReal
  have hRatio : (n : ℝ)/((n : ℝ)-2) ≤ 3 := by
    apply (div_le_iff₀ hSub).mpr
    linarith only [hn']
  calc
    _ = ((n : ℝ)/((n : ℝ)-2)) * ((2*Real.sinh b)/(2*Real.pi)) * Real.exp (-τ) := by
      field_simp [hSub.ne',hP.ne']
    _ ≤ 3 * ((2*Real.sinh b)/(2*Real.pi)) * Real.exp (-τ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRatio (div_nonneg hS hP.le))
        (Real.exp_pos _).le
    _ = _ := by ring

end WP.V5.Local.ConformalWitness.DenseEndpoint
