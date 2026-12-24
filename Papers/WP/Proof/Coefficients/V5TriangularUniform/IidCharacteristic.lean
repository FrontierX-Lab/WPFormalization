import Papers.WP.Proof.Coefficients.V5TriangularUniform.MomentJets

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

def lawExpectation (p : PMF ℕ) (F : ℕ→ℂ) : ℂ := ∑' j : ℕ,(atomMass p j:ℂ)*F j

lemma atom_bind (p : PMF ℕ) (f : ℕ→PMF ℕ) (b : ℕ) :
    atomMass (p.bind f) b=∑' a : ℕ,atomMass p a*atomMass (f a) b := by
  unfold atomMass
  rw [PMF.bind_apply,ENNReal.tsum_toReal_eq (fun a => ENNReal.mul_ne_top (p.apply_ne_top a) ((f a).apply_ne_top b))]
  simp only [ENNReal.toReal_mul]

lemma mixture_mass_summable (p : PMF ℕ) (f : ℕ→PMF ℕ) :
    Summable (fun q : ℕ×ℕ => atomMass p q.1*atomMass (f q.1) q.2) := by
  apply (summable_prod_of_nonneg (fun q => mul_nonneg (atom_nonneg p q.1) (atom_nonneg (f q.1) q.2))).mpr
  refine ⟨fun a => (atom_hasSum_one (f a)).summable.mul_left (atomMass p a),?_⟩
  have he (a : ℕ) : (∑' b : ℕ,atomMass p a*atomMass (f a) b)=atomMass p a := by
    rw [tsum_mul_left,(atom_hasSum_one (f a)).tsum_eq,mul_one]
  simpa only [he] using (atom_hasSum_one p).summable

lemma expectation_bind (p : PMF ℕ) (f : ℕ→PMF ℕ) (F : ℕ→ℂ)
    (hF : ∀ b : ℕ,‖F b‖≤1) :
    lawExpectation (p.bind f) F=lawExpectation p (fun a => lawExpectation (f a) F) := by
  have hs : Summable (fun q : ℕ×ℕ => (atomMass p q.1:ℂ)*(atomMass (f q.1) q.2:ℂ)*F q.2) := by
    apply Summable.of_norm_bounded (mixture_mass_summable p f)
    intro q
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (atom_nonneg p q.1),abs_of_nonneg (atom_nonneg (f q.1) q.2)]
    exact mul_le_of_le_one_right (mul_nonneg (atom_nonneg p q.1) (atom_nonneg (f q.1) q.2)) (hF q.2)
  calc
    _=∑' b : ℕ,∑' a : ℕ,(atomMass p a:ℂ)*(atomMass (f a) b:ℂ)*F b := by
      apply tsum_congr
      intro b
      rw [atom_bind,Complex.ofReal_tsum,←tsum_mul_right]
      apply tsum_congr
      intro a
      rw [Complex.ofReal_mul]
    _=∑' a : ℕ,∑' b : ℕ,(atomMass p a:ℂ)*(atomMass (f a) b:ℂ)*F b := hs.tsum_comm
    _=lawExpectation p (fun a => lawExpectation (f a) F) := by
      apply tsum_congr
      intro a
      dsimp only [lawExpectation]
      rw [←tsum_mul_left]
      apply tsum_congr
      intro b
      ring

lemma expectation_pure (a : ℕ) (F : ℕ→ℂ) : lawExpectation (PMF.pure a) F=F a := by
  classical
  calc
    _=(atomMass (PMF.pure a) a:ℂ)*F a := tsum_eq_single a (fun b hb => by simp [atomMass,PMF.pure_apply,hb])
    _=F a := by simp [atomMass,PMF.pure_apply]

lemma expectation_map (p : PMF ℕ) (g : ℕ→ℕ) (F : ℕ→ℂ) (hF : ∀ b : ℕ,‖F b‖≤1) :
    lawExpectation (p.map g) F=lawExpectation p (fun a => F (g a)) := by
  rw [PMF.map,expectation_bind p (PMF.pure ∘ g) F hF]
  simp only [Function.comp_def,expectation_pure]

lemma phase_norm (j : ℕ) (θ : ℝ) : ‖Complex.exp (Complex.I*θ*j)‖=1 := by
  have he : Complex.I*(θ:ℂ)*(j:ℂ)=(((j:ℝ)*θ:ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [he,Complex.norm_exp_ofReal_mul_I]

lemma characteristic_bind (p : PMF ℕ) (f : ℕ→PMF ℕ) (θ : ℝ) :
    lawCharacteristic (p.bind f) θ=lawExpectation p (fun a => lawCharacteristic (f a) θ) :=
  expectation_bind p f (fun b => Complex.exp (Complex.I*θ*b)) (fun b => (phase_norm b θ).le)

lemma characteristic_map_add (p : PMF ℕ) (s : ℕ) (θ : ℝ) :
    lawCharacteristic (p.map (fun j => s+j)) θ=Complex.exp (Complex.I*θ*s)*lawCharacteristic p θ := by
  change lawExpectation (p.map (fun j => s+j)) (fun j => Complex.exp (Complex.I*θ*j))=_
  rw [expectation_map p _ _ (fun j => (phase_norm j θ).le)]
  change (∑' j : ℕ,(atomMass p j:ℂ)*Complex.exp (Complex.I*θ*(s+j:ℕ)))=_
  rw [lawCharacteristic,←tsum_mul_left]
  apply tsum_congr
  intro j
  have he : Complex.I*(θ:ℂ)*(s+j:ℕ)=Complex.I*θ*s+Complex.I*θ*j := by push_cast;ring
  rw [he,Complex.exp_add]
  ring

lemma characteristic_iid (p : PMF ℕ) (h : ℕ) (θ : ℝ) :
    lawCharacteristic (iidSumLaw p h) θ=(lawCharacteristic p θ)^h := by
  induction h with
  | zero =>
    change lawExpectation (PMF.pure 0) (fun j => Complex.exp (Complex.I*θ*j))=_
    rw [expectation_pure]
    simp
  | succ h ih =>
    change lawCharacteristic ((iidSumLaw p h).bind (fun s => p.map (fun j => s+j))) θ=_
    rw [characteristic_bind]
    simp_rw [characteristic_map_add]
    change (∑' a : ℕ,(atomMass (iidSumLaw p h) a:ℂ)*(Complex.exp (Complex.I*θ*a)*lawCharacteristic p θ))=_
    calc
      _=(∑' a : ℕ,(atomMass (iidSumLaw p h) a:ℂ)*Complex.exp (Complex.I*θ*a))*lawCharacteristic p θ := by
        rw [←tsum_mul_right]
        apply tsum_congr
        intro a
        ring
      _=_ := by change lawCharacteristic (iidSumLaw p h) θ*lawCharacteristic p θ=_;rw [ih,pow_succ]


end WP.V5.CoefficientsVolume.TriangularUniform
