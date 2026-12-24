import Papers.WP.Proof.Analysis.Painleve.Borel.NativeLaplaceOverlap

/-! A single actual holomorphic native solution on the union of same-side
Laplace half-planes. Assertions are restricted to this proved open domain. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter
open scoped Topology

abbrev SignedLaplaceRay (σ : ℝ) := {u : ℂ // ‖u‖=1 ∧ 0<σ*u.im}

def nativeLaplaceUnion (σ : ℝ) : Set ℂ := {x | ∃ u : SignedLaplaceRay σ, x∈nativeLaplaceDomain u.val}

def gluedNativeLaplace (σ : ℝ) (x : ℂ) : ℂ := by
  classical
  exact if hx : x∈nativeLaplaceUnion σ then nativeLaplace (Classical.choose hx).val x else 0

lemma signedLaplaceRay_im_ne_zero {σ : ℝ} (u : SignedLaplaceRay σ) : u.val.im≠0 := by
  intro he
  have hh := u.property.2
  rw [he, mul_zero] at hh
  exact lt_irrefl _ hh

lemma nativeLaplaceUnion_open (σ : ℝ) : IsOpen (nativeLaplaceUnion σ) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨u,hu⟩
  exact Filter.mem_of_superset ((nativeLaplaceDomain_open u.val).mem_nhds hu) (fun y hy => ⟨u,hy⟩)

lemma gluedNativeLaplace_eq_on_ray {σ : ℝ} (hσ : |σ|=1) (u : SignedLaplaceRay σ)
    {x : ℂ} (hx : x∈nativeLaplaceDomain u.val) : gluedNativeLaplace σ x=nativeLaplace u.val x := by
  classical
  have hxU : x∈nativeLaplaceUnion σ := ⟨u,hx⟩
  rw [gluedNativeLaplace, dite_eq_left hxU]
  let v : SignedLaplaceRay σ := Classical.choose hxU
  have hv : x∈nativeLaplaceDomain v.val := Classical.choose_spec hxU
  have hm : 0 < min (σ*v.val.im) (σ*u.val.im) := lt_min v.property.2 u.property.2
  exact nativeLaplace_eqOn_overlap v.property.1 u.property.1 hσ hm (min_le_left _ _) (min_le_right _ _) ⟨hv,hx⟩

lemma gluedNativeLaplace_eventuallyEq_ray {σ : ℝ} (hσ : |σ|=1) (u : SignedLaplaceRay σ)
    {x : ℂ} (hx : x∈nativeLaplaceDomain u.val) :
    gluedNativeLaplace σ=ᶠ[𝓝 x] nativeLaplace u.val := by
  filter_upwards [(nativeLaplaceDomain_open u.val).mem_nhds hx] with y hy
  exact gluedNativeLaplace_eq_on_ray hσ u hy

lemma gluedNativeLaplace_analytic {σ : ℝ} (hσ : |σ|=1) :
    AnalyticOnNhd ℂ (gluedNativeLaplace σ) (nativeLaplaceUnion σ) := by
  rintro x ⟨u,hu⟩
  apply (nativeLaplace_analytic u.property.1 (signedLaplaceRay_im_ne_zero u) x hu).congr
  exact (gluedNativeLaplace_eventuallyEq_ray hσ u hu).symm

/-- The original native equation on the genuinely constructed domain. No
statement outside that domain, or about all `NativeSmall` functions, is made. -/
theorem gluedNativeLaplace_ode {σ : ℝ} (hσ : |σ|=1) {x : ℂ} (hx : x∈nativeLaplaceUnion σ) :
    deriv (deriv (gluedNativeLaplace σ)) x+deriv (gluedNativeLaplace σ) x/x-
      gluedNativeLaplace σ x-(gluedNativeLaplace σ x)^2/2-(392/625:ℂ)/x^4=0 := by
  obtain ⟨u,hu⟩ := hx
  have he := gluedNativeLaplace_eventuallyEq_ray hσ u hu
  rw [he.deriv.deriv_eq, he.deriv_eq, he.eq_of_nhds]
  exact nativeLaplace_ode u.property.1 (signedLaplaceRay_im_ne_zero u) hu

lemma nativeLaplaceUnion_nonempty {σ : ℝ} (hσ : |σ|=1) : (nativeLaplaceUnion σ).Nonempty := by
  have hsquare : σ*σ=1 := by nlinarith [sq_abs σ]
  let u : SignedLaplaceRay σ := ⟨(σ:ℂ)*Complex.I, by
    constructor
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, Complex.norm_I, mul_one]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, add_zero]
      rw [hsquare]
      norm_num⟩
  refine ⟨-(10:ℂ)*(σ:ℂ)*Complex.I, u, ?_⟩
  change rayVolterraWeight (2/|((σ:ℂ)*Complex.I).im|)<
    ((-(10:ℂ)*(σ:ℂ)*Complex.I)*((σ:ℂ)*Complex.I)).re
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  norm_num [rayVolterraWeight, hσ]
  nlinarith

end WP.Analysis.PainleveBorel
