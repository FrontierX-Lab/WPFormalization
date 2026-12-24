import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangTestSpace
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry

noncomputable section
universe u v w
namespace WP.V5.Spectral.CriticalCountProof
open WP.External Real Finset MeasureTheory

lemma primitive_orbital_add {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (f h : ℝ → ℝ) (T : ℝ) :
    huangPrimitiveOrbital H X (f+h) T = huangPrimitiveOrbital H X f T+huangPrimitiveOrbital H X h T := by
  simp only [huangPrimitiveOrbital,Pi.add_apply,mul_add,add_div,sum_add_distrib]

lemma primitive_orbital_smul {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (c : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    huangPrimitiveOrbital H X (c • f) T = c*huangPrimitiveOrbital H X f T := by
  simp only [huangPrimitiveOrbital,Pi.smul_apply,smul_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro γ _
  rw [mul_sum]
  apply sum_congr rfl
  intro ν _
  ring

def primitiveOrbitalLinear {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (T : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := huangPrimitiveOrbital H X f T
  map_add' f h := primitive_orbital_add H X f h T
  map_smul' c f := primitive_orbital_smul H X c f T

lemma orbital_expectation_cutoff_mono {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (g n : ℕ) (f : ℝ → ℝ) (T U : ℝ)
    (hTU : T ≤ U) (hf : ∀ x,T < |x| → f x=0) :
    huangOrbitalExpectation G H g n f T = huangOrbitalExpectation G H g n f U := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun X =>
    huangPrimitiveOrbital_cutoff_mono H X f hTU hf)

lemma orbital_expectation_cutoff_independent {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (g n : ℕ) (f : ℝ → ℝ) (T U : ℝ)
    (hfT : ∀ x,T < |x| → f x=0) (hfU : ∀ x,U < |x| → f x=0) :
    huangOrbitalExpectation G H g n f T = huangOrbitalExpectation G H g n f U := by
  exact (orbital_expectation_cutoff_mono G H g n f T (max T U) (le_max_left _ _) hfT).trans
    (orbital_expectation_cutoff_mono G H g n f U (max T U) (le_max_right _ _) hfU).symm

lemma orbital_integrable_larger_cutoff {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (g n : ℕ) (hg : 3 ≤ g)
    (f : ℝ → ℝ) (T B U : ℝ) (hf : HuangTest f T B) (hTU : T ≤ U) :
    Integrable (fun X => huangPrimitiveOrbital H X f U) (wpProbability G g n) := by
  rcases hf with ⟨hT,hB,hf,hef,hfb,hfs⟩
  have hi := A.orbital_integrable g n hg f T B ⟨hT,hB,hf,hef,hfb,hfs⟩
  exact hi.congr (Filter.Eventually.of_forall fun X =>
    huangPrimitiveOrbital_cutoff_mono H X f hTU hfs)

/-- Actual expectation on the SAME G probability measure, as a linear map on
the actual supported-test submodule. The support choice is proved irrelevant. -/
def actualOrbitalLinear {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (g n : ℕ) (hg : 3 ≤ g) : HuangTestSpace →ₗ[ℝ] ℝ where
  toFun f := huangOrbitalExpectation G H g n f (testCutoff f)
  map_add' f h := by
    let U := max (testCutoff (f+h)) (max (testCutoff f) (testCutoff h))
    have hsU : testCutoff (f+h) ≤ U := le_max_left _ _
    have hfU : testCutoff f ≤ U := (le_max_left _ _).trans (le_max_right _ _)
    have hhU : testCutoff h ≤ U := (le_max_right _ _).trans (le_max_right _ _)
    have hs := test_valid (f+h)
    have hf := test_valid f
    have hh := test_valid h
    rw [orbital_expectation_cutoff_mono G H g n (↑(f+h):ℝ→ℝ) _ U hsU hs.2.2.2.2.2,
      orbital_expectation_cutoff_mono G H g n f _ U hfU hf.2.2.2.2.2,
      orbital_expectation_cutoff_mono G H g n h _ U hhU hh.2.2.2.2.2]
    change (∫ X,huangPrimitiveOrbital H X ((f:ℝ→ℝ)+(h:ℝ→ℝ)) U ∂wpProbability G g n)=_
    simp_rw [primitive_orbital_add]
    exact integral_add
      (orbital_integrable_larger_cutoff G H A g n hg f _ _ U hf hfU)
      (orbital_integrable_larger_cutoff G H A g n hg h _ _ U hh hhU)
  map_smul' c f := by
    let U := max (testCutoff (c • f)) (testCutoff f)
    have hc := test_valid (c • f)
    have hf := test_valid f
    rw [orbital_expectation_cutoff_mono G H g n (↑(c • f):ℝ→ℝ) _ U (le_max_left _ _) hc.2.2.2.2.2,
      orbital_expectation_cutoff_mono G H g n f _ U (le_max_right _ _) hf.2.2.2.2.2]
    change (∫ X,huangPrimitiveOrbital H X (c • (f:ℝ→ℝ)) U ∂wpProbability G g n)=_
    simp_rw [primitive_orbital_smul]
    exact integral_const_mul c _

theorem actualOrbitalLinear_apply {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (g n : ℕ) (hg : 3 ≤ g) (f : HuangTestSpace) (T B : ℝ) (hf : HuangTest f T B) :
    actualOrbitalLinear G H A g n hg f = huangOrbitalExpectation G H g n f T := by
  exact orbital_expectation_cutoff_independent G H g n f (testCutoff f) T
    (test_valid f).2.2.2.2.2 hf.2.2.2.2.2

end WP.V5.Spectral.CriticalCountProof
