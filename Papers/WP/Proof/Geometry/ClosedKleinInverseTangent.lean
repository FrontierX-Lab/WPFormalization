import Papers.WP.Proof.Geometry.KleinHomeomorph
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped UpperHalfPlane
open Set InnerProductGeometry

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The genuine inverse-Klein real tangent map. The actual derivative identification below
is source-level reuse of the accepted derivative calculation, with narrow current imports. -/
def closedKleinTangentMap (p : ℍ) : ℂ →ₗ[ℝ] ℂ where
  toFun v := ⟨kleinDenom p / 2 * (v.re + p.re * v.im),
    kleinDenom p / (4 * p.im) * ((1 - p.re ^ 2 + p.im ^ 2) * v.im - 2 * p.re * v.re)⟩
  map_add' v w := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im] <;> ring
  map_smul' a v := by
    apply Complex.ext <;> simp only [Complex.smul_re, Complex.smul_im, RingHom.id_apply,
      smul_eq_mul] <;> ring

theorem closedKleinTangentMap_injective (p : ℍ) : Function.Injective (closedKleinTangentMap p) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  change kleinDenom p / 2 * (v.re + p.re * v.im) = 0 at hre
  change kleinDenom p / (4 * p.im) *
    ((1 - p.re ^ 2 + p.im ^ 2) * v.im - 2 * p.re * v.re) = 0 at him
  have hD := kleinDenom_pos p
  have hr : v.re + p.re * v.im = 0 := (mul_eq_zero.mp hre).resolve_left (by positivity)
  have hi : (1 - p.re ^ 2 + p.im ^ 2) * v.im - 2 * p.re * v.re = 0 :=
    (mul_eq_zero.mp him).resolve_left (by positivity)
  have he : kleinDenom p * v.im = 0 := by
    dsimp only [kleinDenom]
    linear_combination hi + 2 * p.re * hr
  have hvi : v.im = 0 := (mul_eq_zero.mp he).resolve_left hD.ne'
  apply Complex.ext <;> simp_all

theorem closedKlein_sqrt_defect (p : ℍ) :
    Real.sqrt (1 - Complex.normSq (klein p)) = 2 * p.im / kleinDenom p := by
  have hp : 0 < 2 * p.im / kleinDenom p :=
    div_pos (mul_pos (by norm_num) p.im_pos) (kleinDenom_pos p)
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hp.le).mp
  rw [Real.sq_sqrt (by rw [klein_normSq_identity]; positivity), klein_normSq_identity]
  ring

theorem closedKlein_hasDerivAt_pair {f g : ℝ → ℝ} {df dg t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => (⟨f s, g s⟩ : ℂ)) (⟨df, dg⟩ : ℂ) t := by
  convert hf.ofReal_comp.add (hg.ofReal_comp.mul_const Complex.I) using 1
  · funext s
    exact (Complex.re_add_im (⟨f s, g s⟩ : ℂ)).symm
  · exact (Complex.re_add_im (⟨df, dg⟩ : ℂ)).symm

theorem hasDerivAt_closedKleinInverse_curve (f : ℝ → ℂ) (t : ℝ) (p : ℍ) (v : ℂ)
    (hf : HasDerivAt f v t) (hp : f t = klein p) :
    HasDerivAt (fun s => inverseKlein (f s)) (closedKleinTangentMap p v) t := by
  have hr : HasDerivAt (fun s => (f s).re) v.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hi : HasDerivAt (fun s => (f s).im) v.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hd : HasDerivAt (fun s => 1 - (f s).im) (-v.im) t := by
    simpa using hi.const_sub 1
  have hn : HasDerivAt (fun s => 1 - Complex.normSq (f s))
      (-(2 * (f t).re * v.re + 2 * (f t).im * v.im)) t := by
    convert ((hr.mul hr).add (hi.mul hi)).const_sub 1 using 1
    · funext s
      simp only [Complex.normSq_apply, Pi.add_apply, Pi.mul_apply]
    · ring
  have hdn : 1 - (f t).im ≠ 0 := by
    rw [hp, klein_one_sub_im]
    exact div_ne_zero (by norm_num) (kleinDenom_pos p).ne' 
  have hnn : 1 - Complex.normSq (f t) ≠ 0 := by
    rw [hp, klein_normSq_identity]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 p.im_pos.ne'))
      (pow_ne_zero 2 (kleinDenom_pos p).ne')
  have h := closedKlein_hasDerivAt_pair (hr.div hd hdn) ((hn.sqrt hnn).div hd hdn)
  convert h using 1
  · rfl
  · apply Complex.ext
    · simp only [hp]
      rw [klein_one_sub_im]
      simp only [closedKleinTangentMap, LinearMap.coe_mk, AddHom.coe_mk, klein]
      have hD := (kleinDenom_pos p).ne'
      field_simp
      ring
    · simp only [hp]
      rw [closedKlein_sqrt_defect, klein_one_sub_im]
      simp only [closedKleinTangentMap, LinearMap.coe_mk, AddHom.coe_mk, klein]
      have hD := (kleinDenom_pos p).ne'
      have hy := p.im_pos.ne'
      dsimp only [kleinDenom] at *
      field_simp
      ring

theorem hasDerivAt_closedKleinInverse_affine (p : ℍ) (v : ℂ) :
    HasDerivAt (fun t : ℝ => inverseKlein (klein p + t • v)) (closedKleinTangentMap p v) 0 := by
  apply hasDerivAt_closedKleinInverse_curve _ _ p v
  · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (klein p)
  · simp

end WP.Geometry.HyperbolicGaussBonnet
