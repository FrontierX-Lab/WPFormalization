import Papers.WP.Proof.Local.CoreCover.KleinIdealFaces
import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer

/-! An effective real affine zero line through a finite Klein point is
the original complete geodesic cut by its two ideal circle points. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups MatrixGroups

namespace WP.V5.Local.CoreCover

open WP.V5.Local.ClusterHulls WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel

private theorem complex_mul_coordinates (z d : ℂ) :
    z * d = z.re • d + z.im • (Complex.I * d) := by
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,smul_eq_mul,Complex.I_re,Complex.I_im] <;> ring

theorem affine_collinear_zero {f : ℂ →ᴬ[ℝ] ℝ} (hf : f.contLinear ≠ 0)
    {a b z : ℂ} (hab : a ≠ b) (ha : f a = 0) (hb : f b = 0) (hz : f z = 0) :
    ∃ t : ℝ, z = (1-t) • a + t • b := by
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hdx : f.contLinear d = 0 := by
    have h := f.contLinear_map_vsub b a
    change f.contLinear d = f b - f a at h
    simpa only [ha,hb,sub_self] using h
  have hExpand (w : ℂ) : w = (w/d).re • d + (w/d).im • (Complex.I*d) := by
    have h := complex_mul_coordinates (w/d) d
    rwa [div_mul_cancel₀ _ hd] at h
  have hVal (w : ℂ) : f.contLinear w = (w/d).im * f.contLinear (Complex.I*d) := by
    calc
      f.contLinear w = f.contLinear ((w/d).re • d + (w/d).im • (Complex.I*d)) :=
        congrArg f.contLinear (hExpand w)
      _ = _ := by
        rw [map_add,map_smul,map_smul,hdx,smul_zero,zero_add]
        rfl
  have hD : f.contLinear (Complex.I*d) ≠ 0 := by
    intro hn
    apply hf
    ext w
    rw [hVal w,hn,mul_zero]
    rfl
  have hZA : f.contLinear (z-a) = 0 := by
    have h := f.contLinear_map_vsub z a
    change f.contLinear (z-a) = f z-f a at h
    simpa only [ha,hz,sub_self] using h
  rw [hVal] at hZA
  have hi := (mul_eq_zero.mp hZA).resolve_right hD
  let t := ((z-a)/d).re
  have hZ : z-a=t • d := by
    have h := hExpand (z-a)
    rw [hi,zero_smul,add_zero] at h
    exact h
  refine ⟨t,?_⟩
  have heq : z = t • (b-a)+a := (sub_eq_iff_eq_add.mp hZ)
  rw [heq,smul_sub,sub_smul,one_smul]
  abel

private theorem normSq_affine_combo (a b : ℂ) (t : ℝ) :
    Complex.normSq ((1-t) • a + t • b) =
      (1-t)*Complex.normSq a+t*Complex.normSq b -
        t*(1-t)*Complex.normSq (b-a) := by
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

/-- The original supporting disk chord has no finite point beyond its two
ideal endpoints. -/
theorem affine_zero_mem_ideal_segment {f : ℂ →ᴬ[ℝ] ℝ} (hf : f.contLinear ≠ 0)
    {a b z : ℂ} (hab : a ≠ b) (ha : f a = 0) (hb : f b = 0)
    (haN : ‖a‖ = 1) (hbN : ‖b‖ = 1) (hz : f z = 0) (hzN : ‖z‖ < 1) :
    z ∈ openSegment ℝ a b := by
  obtain ⟨t,ht⟩ := affine_collinear_zero hf hab ha hb hz
  have hEq := normSq_affine_combo a b t
  rw [←ht] at hEq
  simp only [Complex.normSq_eq_norm_sq,haN,hbN,one_pow,mul_one] at hEq
  have hD : 0 < ‖b-a‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
  have hq : ‖z‖^2 < 1 := by nlinarith only [norm_nonneg z,hzN]
  have hProd : 0 < t*(1-t)*‖b-a‖^2 := by linarith only [hEq,hq]
  have he := (mul_pos_iff_of_pos_right hD).mp hProd
  have ht0 : 0 < t := by
    rcases mul_pos_iff.mp he with h | h
    · exact h.1
    · linarith only [h.1, h.2]
  have ht1 : t < 1 := by
    have hv := (mul_pos_iff_of_pos_left ht0).mp he
    linarith
  rw [ht,← AffineMap.lineMap_apply_module]
  exact lineMap_mem_openSegment ℝ _ _ ⟨ht0,ht1⟩


open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut
open WP.V5.Local.ClusterHulls

private theorem affine_zero_of_affine_combo (f : ℂ →ᴬ[ℝ] ℝ) {a b : ℂ}
    (ha : f a = 0) (hb : f b = 0) (t : ℝ) : f ((1-t) • a + t • b) = 0 := by
  rw [← AffineMap.lineMap_apply_module,ContinuousAffineMap.apply_lineMap,
    AffineMap.lineMap_apply_ring,ha,hb]
  ring

private theorem strict_norm_of_ideal_combo {a b : ℂ} (hab : a ≠ b)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ‖(1-t) • a + t • b‖ < 1 := by
  have he := normSq_affine_combo a b t
  simp only [Complex.normSq_eq_norm_sq,ha,hb,one_pow,mul_one] at he
  have hp : 0 < t*(1-t)*‖b-a‖^2 :=
    mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2))
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)))
  have hNormSq : ‖(1-t) • a + t • b‖^2 < 1 := by linarith only [he,hp]
  by_contra! hNot
  have h : 1^2 ≤ ‖(1-t) • a + t • b‖^2 :=
    pow_le_pow_left₀ (by norm_num) hNot 2
  exact hNormSq.not_ge (by simpa only [one_pow] using h)

/-- The complete zero set of a supporting ideal chord is a real PSL-framed
geodesic, including both finite rays on the same hyperbolic line. -/
theorem ideal_chord_zero_eq_conjugate_axis {f : ℂ →ᴬ[ℝ] ℝ} (hf : f.contLinear ≠ 0)
    {a b : ℂ} (hab : a ≠ b) (ha : f a = 0) (hb : f b = 0)
    (haN : ‖a‖ = 1) (hbN : ‖b‖ = 1) :
    ∃ P : SL(2,ℝ), {z : ℍ | f (klein z) = 0} = range (conjugateAxis P) := by
  let pK := (1-(1/3:ℝ)) • a + (1/3:ℝ) • b
  let qK := (1-(2/3:ℝ)) • a + (2/3:ℝ) • b
  have hpN : ‖pK‖ < 1 := strict_norm_of_ideal_combo hab haN hbN (by
    exact ⟨by norm_num,by norm_num⟩)
  have hqN : ‖qK‖ < 1 := strict_norm_of_ideal_combo hab haN hbN (by
    exact ⟨by norm_num,by norm_num⟩)
  let p : ℍ := ⟨inverseKlein pK,inverseKlein_im_pos pK hpN⟩
  let q : ℍ := ⟨inverseKlein qK,inverseKlein_im_pos qK hqN⟩
  have hp : klein p = pK := klein_inverseKlein pK hpN
  have hq : klein q = qK := klein_inverseKlein qK hqN
  have hpq : klein p ≠ klein q := by
    rw [hp,hq]
    intro he
    have hD : qK-pK=(1/3:ℝ) • (b-a) := by
      dsimp only [pK,qK]
      module
    rw [←he,sub_self] at hD
    exact (smul_ne_zero (by norm_num) (sub_ne_zero.mpr hab.symm)) hD.symm
  obtain ⟨F,hPF,hQF⟩ := canonical_exists_pair_vertical p q
  let P := F⁻¹
  have he (y : ℍ) (hy : (F • y).re = 0) : y ∈ range (conjugateAxis P) := by
    obtain ⟨t,ht⟩ := (Axial.Uniqueness.mem_range_axis_iff (F • y)).mpr hy
    exact ⟨t,by change F⁻¹ • axis t = y; rw [ht,inv_smul_smul]⟩
  obtain ⟨g,hg,hZero⟩ := exists_affine_of_isLine (show IsLine (range (conjugateAxis P))
    from ⟨_,isometry_conjugateAxis P,rfl⟩)
  have hpf : f (klein p) = 0 := hp ▸ affine_zero_of_affine_combo f ha hb (1/3)
  have hqf : f (klein q) = 0 := hq ▸ affine_zero_of_affine_combo f ha hb (2/3)
  have hpg : g (klein p) = 0 := (hZero p).mpr (he p hPF)
  have hqg : g (klein q) = 0 := (hZero q).mpr (he q hQF)
  refine ⟨P,?_⟩
  ext w
  change f (klein w) = 0 ↔ _
  rw [←hZero w]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := affine_collinear_zero hf hpq hpf hqf h
    rw [ht]
    exact affine_zero_of_affine_combo g hpg hqg t
  · intro h
    obtain ⟨t,ht⟩ := affine_collinear_zero hg hpq hpg hqg h
    rw [ht]
    exact affine_zero_of_affine_combo f hpf hqf t

end WP.V5.Local.CoreCover
