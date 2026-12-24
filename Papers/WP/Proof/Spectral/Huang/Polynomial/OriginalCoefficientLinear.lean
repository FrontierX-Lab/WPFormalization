import Papers.WP.Proof.Spectral.Huang.Polynomial.OrbitalLinear
import Papers.WP.Proof.Spectral.Huang.Polynomial.ExpansionCoefficientLinear
import Papers.WP.Proof.Spectral.Huang.Classical.HuangOriginalExpansion

noncomputable section
universe u v w
namespace WP.V5.Spectral.CriticalCountProof
open WP.External WP.HigherOrder Real Filter Finset
open scoped Topology

def shiftedOrbitalLinear {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (n i : ℕ) : HuangTestSpace →ₗ[ℝ] ℝ := actualOrbitalLinear G H A (i+3) n (by omega)

def orbitalSeriesCoefficient (κ : HuangCoefficients) (n j : ℕ) (f : HuangTestSpace) : ℝ :=
  if j=0 then huangLeadingOrbital f else κ j n f

lemma orbital_series_sum (κ : HuangCoefficients) (n K : ℕ) (f : HuangTestSpace) (x : ℝ) :
    (∑j∈range (K+1),orbitalSeriesCoefficient κ n j f/x^j) =
      huangLeadingOrbital f+∑j∈Icc 1 K,κ j n f/x^j := by
  have hs : range (K+1) = insert 0 (Icc 1 K) := by
    ext j
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [hs,sum_insert (by simp)]
  simp only [orbitalSeriesCoefficient,pow_zero,div_one]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj0 : j ≠ 0 := by have h := (mem_Icc.mp hj).1; omega
  rw [ite_eq_right hj0]

lemma shifted_genus_tendsto : Tendsto (fun i : ℕ => ((i+3:ℕ):ℝ)) atTop atTop := by
  exact tendsto_atTop_mono (fun i => by exact_mod_cast (Nat.le_add_right i 3))
    (tendsto_natCast_atTop_atTop (R:=ℝ))

/-- The original additive-domain theorem yields a genuine fixed-n inverse-genus
expansion of the actual expectation. There is no new critical-domain claim. -/
theorem original_expansion_to_inverse {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (κ : HuangCoefficients) (C n : ℕ) (h : OriginalOrbitalExpansion G H κ C)
    (f : HuangTestSpace) :
    HasInversePowerExpansion (fun i => shiftedOrbitalLinear G H A n i f)
      (fun i => ((i+3:ℕ):ℝ)) (fun j => orbitalSeriesCoefficient κ n j f) := by
  intro K
  let T := testCutoff f
  let B := testAmplitude f
  have hf : HuangTest f T B := test_valid f
  let threshold : ℝ := (C:ℝ)*(n+1:ℝ)^2+
    ((C*huangOrder K T:ℕ):ℝ)^C*(n+1:ℝ)
  let E : ℝ := ((C*huangOrder K T:ℕ):ℝ)^(C*huangOrder K T)*
    (n+1:ℝ)^(K+2)*exp (3*T)*B
  have hE : 0 ≤ E := by dsimp [E]; have := hf.2.1; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt threshold
  refine ⟨E+1,by positivity,N,?_⟩
  intro i hi
  have hg : 0 < ((i+3:ℕ):ℝ) := by positivity
  have hiR : (N:ℝ) ≤ i := by exact_mod_cast hi
  have hthreshold : threshold ≤ ((i+3:ℕ):ℝ) := by push_cast; linarith
  have hh := h (i+3) n K f T B (by omega) hf hthreshold
  refine ⟨hg,?_⟩
  rw [orbital_series_sum]
  change |huangOrbitalExpectation G H (i+3) n f T-
    (huangLeadingOrbital f+∑j∈Icc 1 K,κ j n f/((i+3:ℕ):ℝ)^j)| ≤ _
  calc
    _ = huangOrbitalRemainder G H κ (i+3) n K f T := by
      unfold huangOrbitalRemainder
      congr 1
      ring
    _ ≤ E/((i+3:ℕ):ℝ)^(K+1) := by convert hh using 1; dsimp [E]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (pow_pos hg _).le

/-- Every chosen original coefficient is a true linear functional on actual
supported Borel tests, proved by asymptotic uniqueness at the same surfaces. -/
def orbitalCoefficientLinear {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (κ : HuangCoefficients) (C n : ℕ) (h : OriginalOrbitalExpansion G H κ C)
    (j : ℕ) : HuangTestSpace →ₗ[ℝ] ℝ :=
  expansionCoefficientLinear (shiftedOrbitalLinear G H A n) (fun i => ((i+3:ℕ):ℝ))
    (orbitalSeriesCoefficient κ n) shifted_genus_tendsto
    (original_expansion_to_inverse G H A κ C n h) j

lemma orbitalCoefficientLinear_apply {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (κ : HuangCoefficients) (C n : ℕ) (h : OriginalOrbitalExpansion G H κ C)
    (j : ℕ) (hj : 1 ≤ j) (f : HuangTestSpace) :
    orbitalCoefficientLinear G H A κ C n h j f = κ j n f := by
  change (if j=0 then huangLeadingOrbital f else κ j n f)=_
  exact ite_eq_right (by omega)

theorem original_coefficient_unique {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (κ κ' : HuangCoefficients) (C C' n : ℕ)
    (h : OriginalOrbitalExpansion G H κ C) (h' : OriginalOrbitalExpansion G H κ' C')
    (j : ℕ) (hj : 1 ≤ j) (f : HuangTestSpace) : κ j n f=κ' j n f := by
  have he := inverse_power_expansion_unique (fun i => shiftedOrbitalLinear G H A n i f)
    (fun i => ((i+3:ℕ):ℝ)) (fun k => orbitalSeriesCoefficient κ n k f)
    (fun k => orbitalSeriesCoefficient κ' n k f) shifted_genus_tendsto
    (original_expansion_to_inverse G H A κ C n h f)
    (original_expansion_to_inverse G H A κ' C' n h' f)
  have hh := congrFun he j
  simpa only [orbitalSeriesCoefficient,ite_eq_right (show j≠0 by omega)] using hh

def originalCanonicalCoefficientLinear {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (n j : ℕ) : HuangTestSpace →ₗ[ℝ] ℝ :=
  orbitalCoefficientLinear G H A (originalCoefficients G H A) (originalExpansionConstant G H A)
    n (originalExpansionConstant_spec G H A).2 j

theorem originalCanonicalCoefficientLinear_apply {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (n j : ℕ) (hj : 1 ≤ j) (f : HuangTestSpace) :
    originalCanonicalCoefficientLinear G H A n j f = originalCoefficients G H A j n f :=
  orbitalCoefficientLinear_apply G H A _ _ _ _ j hj f

def actualLeadingOrbitalLinear {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) :
    HuangTestSpace →ₗ[ℝ] ℝ := originalCanonicalCoefficientLinear G H A 0 0

lemma actualLeadingOrbitalLinear_apply {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H) (f : HuangTestSpace) :
    actualLeadingOrbitalLinear G H A f = huangLeadingOrbital f := rfl

end WP.V5.Spectral.CriticalCountProof
