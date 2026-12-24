import Papers.WP.Proof.Local.GenuineCutModuli.MobiusDilationSlope
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalLiftedWallFarOrientation
import Mathlib.Order.Filter.AtTopBot.Field

/-! A physically chosen endpoint of an actual axial orbit gives the
strict transverse sign of any point on its lifted wall. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicBoundary

open WP.Topology.FreePuncturedWinding
open WP.V5.Local.MarkedReference WP.V5.Local.FN WP.V5.Stage1.FermiCollar

/-- For a genuine expanding ideal endpoint off the normalized axis,
the slope diverges with its literal first-column sign. -/
theorem mobiusDilationSlope_signed_atTop (A : SL(2,ℝ)) (z : ℍ)
    (hA : A 0 0*A 1 0 ≠ 0) :
    Tendsto (fun t : ℝ => (A 0 0*A 1 0)*mobiusDilationSlope A z t) atTop atTop := by
  let a := A 0 0*A 1 0
  let c := a*(a*(z.re^2+z.im^2)/z.im)
  have hc : 0 < c := by
    dsimp [c]
    rw [← mul_div_assoc,← mul_assoc]
    exact div_pos (mul_pos (mul_self_pos.mpr hA)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos))) z.im_pos
  have h := (mobiusDilationSlope_div_exp_atTop A z).const_mul a
  have hEventually : ∀ᶠ t : ℝ in atTop, c / 2 < a*(mobiusDilationSlope A z t / Real.exp t) :=
    h.eventually_const_lt (by linarith only [hc])
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [hEventually, (Real.tendsto_exp_atTop.const_mul_atTop (by linarith only [hc] : 0 < c/2)).eventually_ge_atTop b]
    with t hs hb
  apply hb.trans
  have hp := mul_le_mul_of_nonneg_right hs.le (Real.exp_pos t).le
  have hRight : (a*(mobiusDilationSlope A z t/Real.exp t))*Real.exp t = a*mobiusDilationSlope A z t := by
    rw [mul_assoc,div_mul_cancel₀ _ (Real.exp_ne_zero t)]
  rw [hRight] at hp
  exact hp

/-- A closed target strip in a continuous cyclically equivariant plane
marking has bounded original transverse coordinate in its preimage. -/
theorem periodic_plane_bounded_preimage_strip (H : ℂ ≃ₜ ℂ) (L B : ℝ) (hB : B ≠ 0)
    (hP : ∀ z, H (WP.Topology.FreePuncturedWinding.planeVerticalTranslation L z) =
      WP.Topology.FreePuncturedWinding.planeVerticalTranslation B (H z))
    (R : ℝ) : ∃ C : ℝ, ∀ z : ℂ, |(H z).re| ≤ R → |z.re| ≤ C := by
  have hInv (z : ℂ) : H.symm (planeVerticalTranslation B z) =
      planeVerticalTranslation L (H.symm z) := by
    apply H.injective
    rw [hP,H.apply_symm_apply,H.apply_symm_apply]
  have hInvP (x : ℝ) : Periodic (fun y : ℝ => (H.symm ⟨x,y⟩).re) |B| := by
    have hp : Periodic (fun y : ℝ => (H.symm ⟨x,y⟩).re) B := by
      intro y
      have h := congrArg Complex.re (hInv ⟨x,y⟩)
      exact h
    by_cases hb : 0 ≤ B
    · simpa only [abs_of_nonneg hb] using hp
    · simpa only [abs_of_neg (lt_of_not_ge hb)] using hp.neg
  have ⟨C,hC⟩ := WP.Topology.FreePuncturedWinding.abs_le_on_plane_periodic_strip
    (fun z => (H.symm z).re) (Complex.continuous_re.comp H.symm.continuous)
    |B| (abs_pos.mpr hB) hInvP (-R) R
  refine ⟨C,fun z hz => ?_⟩
  have h := hC (H z) (abs_le.mp hz)
  simpa only [H.symm_apply_apply] using h

/-- Escape of a signed physical slope is escape of the absolute Fermi radius. -/
theorem tendsto_abs_arsinh_of_signed_slope {α : Type*} {l : Filter α}
    (a : ℝ) (f : α → ℝ) (hf : Tendsto (fun t => a*f t) l atTop) :
    Tendsto (fun t => |Real.arsinh (f t)|) l atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  filter_upwards [hf.eventually_gt_atTop (|a| * Real.sinh |b|)] with t ht
  by_contra! hn
  have ht' : |Real.arsinh (f t)| ≤ |b| := hn.le.trans (le_abs_self _)
  have h := Real.sinh_strictMono.monotone ht'
  rw [← Real.abs_sinh, Real.sinh_arsinh] at h
  have hprod := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  rw [← abs_mul] at hprod
  exact (not_lt_of_ge ((le_abs_self _).trans hprod)) ht

private theorem arsinh_strict_product (a x : ℝ) (h : 0 < a*x) : 0 < a*Real.arsinh x := by
  rcases mul_pos_iff.mp h with ⟨ha,hx⟩ | ⟨ha,hx⟩
  · exact mul_pos ha (Real.arsinh_pos_iff.mpr hx)
  · exact mul_pos_of_neg_of_neg ha (Real.arsinh_neg_iff.mpr hx)

/-- The actual normalized marking transfers the signs of paired genuine
axial rays. A ray that is transverse to the original wall at its first
ideal endpoint remains transverse to the target wall, with the original
deck period sign. -/
theorem normalized_marking_ray_column_sign {α : Type*} {l : Filter α} [NeBot l]
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (L B : ℝ) (hL : 0 < L) (hB : B ≠ 0)
    (hP : ∀ z : ℍ,
      F ((⟨Real.exp L,Real.exp_pos L⟩ : {x : ℝ // 0 < x}) • z) =
        (⟨Real.exp B,Real.exp_pos B⟩ : {x : ℝ // 0 < x}) • F z)
    (P Q : SL(2,ℝ)) (x y : ℍ) (r s : α → ℝ)
    (hr : Tendsto r l atTop) (hs : Tendsto s l atTop)
    (hRays : ∀ n : α, F (P • ((⟨Real.exp (r n),Real.exp_pos (r n)⟩ : {x : ℝ // 0 < x}) • x)) =
      Q • ((⟨Real.exp (s n),Real.exp_pos (s n)⟩ : {x : ℝ // 0 < x}) • y))
    (hP₀ : P 0 0*P 1 0 ≠ 0) : 0 < B*(P 0 0*P 1 0)*(Q 0 0*Q 1 0) := by
  obtain ⟨R,hR,hFar⟩ := original_periodic_fermi_deep_shore_sign F hF 1 1 L B hL hB
    (by simpa only [inv_one,one_smul] using hP)
  simp only [inv_one,one_smul] at hFar
  let A := P 0 0*P 1 0
  let C := Q 0 0*Q 1 0
  let u (n : α) : ℍ := P • ((⟨Real.exp (r n),Real.exp_pos (r n)⟩ : {x : ℝ // 0 < x}) • x)
  let v (n : α) : ℍ := Q • ((⟨Real.exp (s n),Real.exp_pos (s n)⟩ : {x : ℝ // 0 < x}) • y)
  have hu : Tendsto (fun n : α => A*mobiusDilationSlope P x (r n)) l atTop :=
    (mobiusDilationSlope_signed_atTop P x hP₀).comp hr
  have huAbs : Tendsto (fun n : α => |(fermiCoordinates (u n)).1|) l atTop :=
    tendsto_abs_arsinh_of_signed_slope A (fun n => mobiusDilationSlope P x (r n)) hu
  let E := physicalFermiPlane
  let H := E.symm.trans (F.trans E)
  have hE (z : ℍ) : H (E z) = E (F z) := by
    change E (F (E.symm (E z))) = _
    rw [E.symm_apply_apply]
  have hHP (z : ℂ) : H (planeVerticalTranslation L z) = planeVerticalTranslation B (H z) := by
    obtain ⟨w,rfl⟩ := E.surjective z
    change H (planeVerticalTranslation L (physicalFermiPlane w)) = _
    rw [← physicalFermiPlane_dilation,hE,hE,hP,physicalFermiPlane_dilation]
  have hC : C ≠ 0 := by
    intro hC₀
    have hvLim := (mobiusDilationSlope_atTop_of_column_product_zero Q y hC₀).comp hs
    have hvAbs := ((Real.continuous_arsinh.continuousAt.tendsto.comp hvLim).abs)
    let S := |Real.arsinh ((Q 0 0*Q 1 1+Q 0 1*Q 1 0)*y.re/y.im)|+1
    have hS : ∀ᶠ n : α in l, |(fermiCoordinates (v n)).1| < S :=
      hvAbs.eventually_lt_const (by dsimp [S]; linarith only)
    obtain ⟨D,hD⟩ := periodic_plane_bounded_preimage_strip H L B hB hHP S
    obtain ⟨n,huN,hvN⟩ := ((huAbs.eventually_gt_atTop D).and hS).exists
    have hBound : |(H (E (u n))).re| ≤ S := by
      rw [hE,hRays n]
      exact hvN.le
    exact huN.not_ge (hD (E (u n)) hBound)
  have hv : Tendsto (fun n : α => C*mobiusDilationSlope Q y (s n)) l atTop :=
    (mobiusDilationSlope_signed_atTop Q y hC).comp hs
  obtain ⟨n,hrN,huN,hvN⟩ := ((huAbs.eventually_gt_atTop R).and
    ((hu.eventually_gt_atTop 0).and (hv.eventually_gt_atTop 0))).exists
  let a := (fermiCoordinates (u n)).1
  let c := (fermiCoordinates (v n)).1
  have ha : 0 < A*a := arsinh_strict_product _ _ huN
  have hc : 0 < C*c := arsinh_strict_product _ _ hvN
  have hbc := hFar (u n) hrN
  have hPair : F (u n) = v n := hRays n
  have hbc' : 0 < (B*a)*c := by simpa only [hPair] using hbc
  have h := mul_pos (mul_pos hbc' ha) hc
  rw [show (((B*a)*c)*(A*a))*(C*c) = (B*A*C)*(a^2*c^2) by ring] at h
  exact ((mul_pos_iff.mp h).resolve_right (fun hn => (mul_nonneg (sq_nonneg a) (sq_nonneg c)).not_gt hn.2)).1

end WP.Geometry.HyperbolicBoundary
