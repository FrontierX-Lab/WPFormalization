import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology
namespace WP.V5.Spectral.WeakLinear
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Product integrability for both ORIGINAL coordinate tests. -/
theorem coordinate_test_integrable {Omega : Set Plane} (hO : IsOpen Omega)
    (phi : Plane→ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) phi) (hc : HasCompactSupport phi)
    (hs : tsupport phi⊆Omega) (v : Plane) (f : Plane→ℂ)
    (hf : LocallyIntegrableOn f Omega volume) :
    Integrable (fun p=>f p*(fderiv ℝ phi p v:ℂ)) volume :=
  actual_test_mul_integrable hO _ ((hp.fderiv_right (by simp)).clm_apply contDiff_const)
    (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs) f hf

/-- Genuine linear closure of the ORIGINAL distributional IBP relation. -/
theorem weak_add {Omega : Set Plane} (hO : IsOpen Omega)
    {f fx fy g gx gy : Plane→ℂ} (hf : WeakGradientOn Omega f fx fy)
    (hg : WeakGradientOn Omega g gx gy) :
    WeakGradientOn Omega (f+g) (fx+gx) (fy+gy) := by
  refine ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,hf.2.2.1.add hg.2.2.1,?_⟩
  intro phi hp hc hs
  have hfx := coordinate_test_integrable hO phi hp hc hs (1,0) f hf.1
  have hgx := coordinate_test_integrable hO phi hp hc hs (1,0) g hg.1
  have hfy := coordinate_test_integrable hO phi hp hc hs (0,1) f hf.1
  have hgy := coordinate_test_integrable hO phi hp hc hs (0,1) g hg.1
  change Integrable (fun p=>f p*(testX phi p:ℂ)) volume at hfx
  change Integrable (fun p=>g p*(testX phi p:ℂ)) volume at hgx
  change Integrable (fun p=>f p*(testY phi p:ℂ)) volume at hfy
  change Integrable (fun p=>g p*(testY phi p:ℂ)) volume at hgy
  have hFX := actual_test_mul_integrable hO phi hp hc hs fx hf.2.1
  have hGX := actual_test_mul_integrable hO phi hp hc hs gx hg.2.1
  have hFY := actual_test_mul_integrable hO phi hp hc hs fy hf.2.2.1
  have hGY := actual_test_mul_integrable hO phi hp hc hs gy hg.2.2.1
  have hF := weakGradientOn_full_formula hf phi hp hc hs
  have hG := weakGradientOn_full_formula hg phi hp hc hs
  have hd (v : Plane) : tsupport (fun p=>fderiv ℝ phi p v)⊆Omega :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  rw [actual_test_mul_integral_full Omega (testX phi) (hd (1,0)) (f+g),
    actual_test_mul_integral_full Omega (testY phi) (hd (0,1)) (f+g),
    actual_test_mul_integral_full Omega phi hs (fx+gx),actual_test_mul_integral_full Omega phi hs (fy+gy)]
  constructor
  · simp only [Pi.add_apply,add_mul]
    rw [integral_add hfx hgx,integral_add hFX hGX,hF.1,hG.1]
    ring
  · simp only [Pi.add_apply,add_mul]
    rw [integral_add hfy hgy,integral_add hFY hGY,hF.2,hG.2]
    ring

/-- Complex scalar closure keeps the same compact tests and exact signs. -/
theorem weak_smul {Omega : Set Plane} {f fx fy : Plane→ℂ}
    (hf : WeakGradientOn Omega f fx fy) (a : ℂ) :
    WeakGradientOn Omega (a • f) (a • fx) (a • fy) := by
  refine ⟨hf.1.smul a,hf.2.1.smul a,hf.2.2.1.smul a,?_⟩
  intro phi hp hc hs
  have h := hf.2.2.2 phi hp hc hs
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul,h.1,h.2,mul_neg]
  exact ⟨True.intro,True.intro⟩

theorem weak_zero (Omega : Set Plane) :
    WeakGradientOn Omega (0:Plane→ℂ) 0 0 := by
  have hz := (integrable_zero Plane ℂ volume).locallyIntegrable.locallyIntegrableOn Omega
  refine ⟨hz,hz,hz,?_⟩
  intro phi hp hc hs
  simp only [Pi.zero_apply,zero_mul,integral_zero,neg_zero,and_self]

theorem weak_finset_sum {I : Type*} (s : Finset I) {Omega : Set Plane} (hO : IsOpen Omega)
    (f fx fy : I→Plane→ℂ) (hf : ∀ i∈s, WeakGradientOn Omega (f i) (fx i) (fy i)) :
    WeakGradientOn Omega (∑ i∈s,f i) (∑ i∈s,fx i) (∑ i∈s,fy i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using weak_zero Omega
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact weak_add hO (hf i (Finset.mem_insert_self i s))
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))


/-- Complex conjugation preserves the SAME real-test distributional gradient. -/
theorem weak_conj {Omega : Set Plane} {f fx fy : Plane→ℂ}
    (hf : WeakGradientOn Omega f fx fy) :
    WeakGradientOn Omega (fun p=>star (f p)) (fun p=>star (fx p)) (fun p=>star (fy p)) := by
  refine ⟨Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp hf.1,
    Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp hf.2.1,
    Complex.conjCLE.toContinuousLinearMap.locallyIntegrableOn_comp hf.2.2.1,?_⟩
  intro phi hp hc hs
  have h := hf.2.2.2 phi hp hc hs
  constructor
  · have hx := congrArg (starRingEnd ℂ) h.1
    rw [map_neg,←integral_conj,←integral_conj] at hx
    simp only [map_mul,Complex.conj_ofReal] at hx
    simpa only [starRingEnd_apply] using hx
  · have hy := congrArg (starRingEnd ℂ) h.2
    rw [map_neg,←integral_conj,←integral_conj] at hy
    simp only [map_mul,Complex.conj_ofReal] at hy
    simpa only [starRingEnd_apply] using hy

/-- Real parts use the original complex IBP relation, not another weak derivative. -/
theorem weak_real_part {Omega : Set Plane} (hO : IsOpen Omega) {f fx fy : Plane→ℂ}
    (hf : WeakGradientOn Omega f fx fy) :
    WeakGradientOn Omega (fun p=>((f p).re:ℂ)) (fun p=>((fx p).re:ℂ)) (fun p=>((fy p).re:ℂ)) := by
  have h := weak_smul (weak_add hO hf (weak_conj hf)) (2:ℂ)⁻¹
  have heq (z : ℂ) : (z.re:ℂ)=(2:ℂ)⁻¹*(z+star z) := by
    apply Complex.ext
    · simp [Complex.mul_re]
      ring
    · simp [Complex.mul_im]
  convert h using 1 <;> funext p <;> exact heq _

/-- Imaginary parts are Re(-i f), preserving the original axis conventions. -/
theorem weak_imag_part {Omega : Set Plane} (hO : IsOpen Omega) {f fx fy : Plane→ℂ}
    (hf : WeakGradientOn Omega f fx fy) :
    WeakGradientOn Omega (fun p=>((f p).im:ℂ)) (fun p=>((fx p).im:ℂ)) (fun p=>((fy p).im:ℂ)) := by
  have h := weak_real_part hO (weak_smul hf (-Complex.I))
  convert h using 1 <;> funext p <;> simp [Complex.mul_re]

end WP.V5.Spectral.WeakLinear
