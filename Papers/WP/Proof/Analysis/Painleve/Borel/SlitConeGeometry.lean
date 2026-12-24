import Papers.WP.Proof.Analysis.Painleve.Borel.BorelRayGeometry
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set
open WP.External.PainleveAnalytic

def signedSlitCone (σ η : ℝ) : Set ℂ := {z | η*‖z‖<σ*z.im+η/2}

lemma signedSlitCone_open (σ η : ℝ) : IsOpen (signedSlitCone σ η) := by
  apply isOpen_lt
  · fun_prop
  · fun_prop

lemma signedSlitCone_convex (σ : ℝ) {η : ℝ} (hη : 0≤η) : Convex ℝ (signedSlitCone σ η) := by
  let L : ℂ→ₗ[ℝ]ℝ := σ • Complex.imLm
  have hn : ConvexOn ℝ (univ : Set ℂ) (fun z => η*‖z‖) :=
    ConvexOn.smul hη convexOn_univ_norm
  have hl : ConcaveOn ℝ (univ : Set ℂ) (fun z => σ*z.im) := L.concaveOn convex_univ
  have he : signedSlitCone σ η={z∈(univ : Set ℂ) | (η*‖z‖-σ*z.im)<η/2} := by
    ext z
    simp only [signedSlitCone, mem_ofPred_eq, mem_univ, true_and]
    constructor <;> intro h <;> linarith
  rw [he]
  exact (hn.sub hl).convex_lt (η/2)

lemma signedSlitCone_zero_mem (σ : ℝ) {η : ℝ} (hη : 0<η) : (0:ℂ)∈signedSlitCone σ η := by
  change η*‖(0:ℂ)‖<σ*(0:ℂ).im+η/2
  simpa using half_pos hη

lemma signedSlitCone_subset_borelSlit (σ : ℝ) {η : ℝ} (hη : 0<η) :
    signedSlitCone σ η ⊆ borelSlit := by
  intro z hz
  by_cases hi : z.im=0
  · right
    have hn : ‖z‖<1/2 := by
      change η*‖z‖<σ*z.im+η/2 at hz
      rw [hi, mul_zero, zero_add] at hz
      nlinarith
    exact (Complex.abs_re_le_norm z).trans_lt (hn.trans (by norm_num))
  · exact Or.inl hi

lemma signedSlitCone_ray_mem {u : ℂ} (hunit : ‖u‖=1) {σ η : ℝ}
    (hη : 0<η) (hu : η≤σ*u.im) (R : ℝ) (hR : 0≤R) :
    (R:ℂ)*u∈signedSlitCone σ η := by
  have hn : ‖(R:ℂ)*u‖=R := by rw [norm_mul, Complex.norm_of_nonneg hR, hunit, mul_one]
  change η*‖(R:ℂ)*u‖<σ*((R:ℂ)*u).im+η/2
  rw [hn]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hh := mul_le_mul_of_nonneg_right hu hR
  nlinarith

lemma signedSlitCone_segment_ray_mem {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) {σ η : ℝ}
    (hη : 0<η) (hdu : η≤σ*u.im) (hdv : η≤σ*v.im) (R : ℝ) (hR : 0≤R)
    {t : ℝ} (ht : t∈Icc 0 1) :
    (R:ℂ)*u+(t:ℂ)*((R:ℂ)*v-(R:ℂ)*u)∈signedSlitCone σ η := by
  simpa only [Complex.real_smul] using (signedSlitCone_convex σ hη.le).add_smul_sub_mem
    (signedSlitCone_ray_mem hu hη hdu R hR) (signedSlitCone_ray_mem hv hη hdv R hR) ht

end WP.Analysis.PainleveBorel
