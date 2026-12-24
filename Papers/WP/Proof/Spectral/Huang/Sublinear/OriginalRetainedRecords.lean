import Papers.WP.Proof.Spectral.Huang.LocalRecords.OneRecordError
import Papers.WP.Proof.Spectral.Huang.RecordCounting.RetainedRecordCardinality
import Papers.WP.Proof.Spectral.Huang.Scalar.RetainedCostBudget
import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.EndpointError
import Papers.WP.Proof.Spectral.Huang.Simple.NonseparatingCoefficientLimits

/-! The three retained-record estimates at the linear thresholds of Lemma S.2. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v

namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset Real
attribute [local instance] Classical.propDecidable

/-- For a fixed deficit, the recording alphabet is sized by that deficit.
The index of the large block is counted once and its two coordinates are zero. -/
theorem retained_record_card_exact_deficit {k : ℕ} (p : CarrierPattern k)
    (h a R δ : ℕ) (hst : 3 ≤ 2*h+a+k) :
    Fintype.card {e : RetainedRecord p h a R // e.val.deficit h a = δ} ≤
      p.blocks.card*(δ+3)^(2*(p.blocks.card-1)) := by
  let f (e : {e : RetainedRecord p h a R // e.val.deficit h a = δ}) :
      RetainedRecord p h a δ := resizeRecord e.val δ hst e.property.le
  have hf : Function.Injective f := by
    intro e e' he
    have hh := resizeRecord_injective (p := p) (R := R) δ hst
      (a₁ := ⟨e.val,e.property.le⟩) (a₂ := ⟨e'.val,e'.property.le⟩) he
    exact Subtype.ext (congrArg (fun x : {r : RetainedRecord p h a R // r.val.deficit h a ≤ δ} => x.val) hh)
  exact (Fintype.card_le_of_injective f hf).trans (retained_record_card_bound_exact p h a δ)

private theorem retained_cost_le {B : ℝ} {c : ℕ} (hB : 1 ≤ B) (hc : 2 ≤ c) :
    ∃ D : ℕ, 8 ≤ D ∧ ∀ (R δ H t : ℕ), R+1 ≤ t → δ ≤ R → H ≤ R+1 →
      B^δ*(δ.factorial:ℝ)*(((c*(R-δ+H+δ+1):ℕ):ℝ)^(c*(R-δ+1))) ≤
        ((D*t:ℕ):ℝ)^(D*t) := by
  obtain ⟨D,hD,_,h⟩ := retained_record_cost_budget B c hB hc
  refine ⟨D,hD,?_⟩
  intro R δ H t hRt hδ hH
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ 1*(R+3:ℝ)^(2*(1:ℕ)) by
    rw [one_mul]
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) R]))).trans ?_
  simpa only [Nat.cast_one] using h t R δ H 1 (by omega) hRt hδ hH (by omega)

private theorem retained_power_mono {C D r t i j : ℕ} (hCD : C ≤ D) (hrt : r ≤ t)
    (hij : i ≤ j) (hDt : 1 ≤ D*t) : ((C*r:ℕ):ℝ)^i ≤ ((D*t:ℕ):ℝ)^j :=
  (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_le_mul hCD hrt) _).trans
    (pow_le_pow_right₀ (by exact_mod_cast hDt) hij)

/-- The original individual-record bound, nonseparating expansion and
individual separating-endpoint bound with a single uniform constant.
The first inequalities preserve the actual outside-label exponents. -/
theorem original_retained_record_estimates_S2 {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℕ, 8 ≤ C ∧
    (∀ {k : ℕ} (p : CarrierPattern k) (h a R n g : ℕ) (e : RetainedRecord p h a R),
      3 ≤ 2*h+a+k → e.val.outside a ≤ n →
      let t := R+carrierComplexity h a k+1
      let δ := e.val.deficit h a
      let J := R-δ
      ((C*t:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      let Λ := ∑ i, x i
      let error := |p.jacobian x*recordPrefactor G e n x*recordRatioError G e g n x|
      let weight := ((C*t:ℕ):ℝ)^(C*t)*(1+Λ)^(2*t)*exp Λ
      error ≤ (n+1:ℝ)^(e.val.outside a+J+1)/(g:ℝ)^(R+1)*weight ∧
      (n+1:ℝ)^(e.val.outside a+J+1)/(g:ℝ)^(R+1)*weight ≤
        (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*weight ∧
      Fintype.card {e' : RetainedRecord p h a R // e'.val.deficit h a = δ} ≤
        p.blocks.card*(δ+3)^(2*(p.blocks.card-1)) ∧
      p.blocks.card*(δ+3)^(2*(p.blocks.card-1)) ≤ (C*t)^(C*t)) ∧
    (∀ (g n R : ℕ) (x : ℝ), 0 ≤ x → ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      |huangNonseparatingKernel G g n x-simpleLeadingKernel x-
        ∑ j ∈ Icc 1 R, nonseparatingVolumeCoefficient G n j x/(g:ℝ)^j| ≤
      (n+1:ℝ)^(R+1)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1))*(1+x)^(2*R+2)*exp x) ∧
    (∀ (R n g : ℕ) (e : AvailableRetainedEndpoint R n) (x : ℝ), 0 ≤ x →
      ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      let δ := endpointDeficit e
      let a₀ := (e.val.2.val.2:ℕ)
      let error := |endpointPrefactor G e x*(endpointGiantBoundaryRatio G g e x-endpointPrefix G e g x)|
      let weight := ((C*(R+1):ℕ):ℝ)^(C*(R+1))*(1+x)^(2*R+2)*exp x
      a₀ ≤ δ+1 ∧ error ≤ (n+1:ℝ)^(a₀+(R-δ)+1)/(g:ℝ)^(R+1)*weight ∧
      (n+1:ℝ)^(a₀+(R-δ)+1)/(g:ℝ)^(R+1)*weight ≤ (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*weight) := by
  obtain ⟨U,hU,c,C₁,hc,hC₁,hRecord⟩ := one_record_error_sharp P G
  obtain ⟨B,c',C₂,hB,hc',_,hEnd⟩ := actual_endpoint_error_sharp P G
  obtain ⟨C₃,_,hNonsep,_⟩ := classical_nonseparating_local_volume G
  let U' := U*(4*Real.pi^2)
  have hU' : 1 ≤ U' := one_le_mul_of_one_le_of_one_le hU (by nlinarith [Real.pi_gt_three])
  obtain ⟨D₁,_,hCost₁⟩ := retained_cost_le hU' hc
  obtain ⟨D₂,_,hCost₂⟩ := retained_cost_le hB hc'
  let C := max C₁ (max C₂ (max C₃ (max D₁ D₂)))
  have h₁ : C₁ ≤ C := le_max_left _ _
  have h₂ : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : C₃ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD₁ : D₁ ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hD₂ : D₂ ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hC : 8 ≤ C := hC₁.trans h₁
  have hDom (D r t n g : ℕ) (hD : D ≤ C) (hrt : r ≤ t) (ht : 1 ≤ t)
      (hg : ((C*t:ℕ):ℝ)^C*(n+1:ℝ) ≤ g) : ((D*r:ℕ):ℝ)^D*(n+1:ℝ) ≤ g :=
    (mul_le_mul_of_nonneg_right (retained_power_mono hD hrt hD (Nat.mul_pos (by omega) (by omega))) (by positivity)).trans hg
  refine ⟨C,hC,?_,?_,?_⟩
  · intro k p h a R n g e hst hn t δ J hg x hx Λ error weight
    have hδ : δ ≤ R := e.property.2.2.2
    have hRt : R+1 ≤ t := by dsimp only [t]; omega
    have hdt : 1 ≤ C*t := Nat.mul_pos (by omega) (by omega)
    have hΛ : 0 ≤ Λ := sum_nonneg fun i _ => hx i
    have hH := record_shift_le_order e hst
    have hdeg : k+2*(R-δ)+2 ≤ 2*t := by
      have hm : carrierComplexity h a k ≤ δ := record_complexity_le_deficit e hst
      dsimp only [t,carrierComplexity] at *
      omega
    have hRecord' := hRecord p h a R n g 0 e hst hn
      (by simpa only [huangOrder,Nat.ceil_zero,add_zero] using hDom C₁ (R+1) t n g h₁ hRt (by omega) hg) x hx
    have hcost := (hCost₁ R δ (e.val.shift h) t hRt hδ hH).trans
      (retained_power_mono hD₁ (le_refl t) (Nat.mul_le_mul_right t hD₁) hdt)
    have hU₀ : 0 ≤ U := zero_le_one.trans hU
    have hP : 1 ≤ 1+Λ := by linarith
    have hOut : e.val.outside a+J+1 ≤ R+2 := by
      have hA := record_shift_outside_budget e hst
      dsimp only [J,δ] at *
      omega
    refine ⟨?_,?_,retained_record_card_exact_deficit p h a R δ hst,?_⟩
    · refine hRecord'.trans ?_
      let w := (n+1:ℝ)^(e.val.outside a+J+1)/(g:ℝ)^(R+1)
      let K := U'^δ*(δ.factorial:ℝ)*(((c*(R-δ+e.val.shift h+δ+1):ℕ):ℝ)^(c*(R-δ+1)))
      have hK₀ : 0 ≤ K := by dsimp only [K,U']; positivity
      change w * (U'^δ*(δ.factorial:ℝ)) * _ * _ * exp Λ ≤ w * weight
      calc
        _ = w*(K*(1+Λ)^(k+2*(R-δ)+2)*exp Λ) := by dsimp only [K]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul hcost (pow_le_pow_right₀ hP hdeg)
            (by positivity) (by positivity)) (exp_pos _).le) (by dsimp only [w]; positivity)
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hOut) (by positivity))
        (by dsimp only [weight]; positivity)
    · have hb : p.blocks.card ≤ δ := by
        have hi := component_index_budget e hst
        omega
      have ht : δ+3 ≤ C*t := by nlinarith
      have hb' : p.blocks.card ≤ C*t := by omega
      calc
        _ ≤ (C*t)*(C*t)^(2*(p.blocks.card-1)) :=
          Nat.mul_le_mul hb' (Nat.pow_le_pow_left ht _)
        _ = (C*t)^(2*(p.blocks.card-1)+1) := by rw [pow_succ,mul_comm]
        _ ≤ (C*t)^(C*t) := Nat.pow_le_pow_right hdt (by nlinarith [Nat.sub_le p.blocks.card 1])
  · intro g n R x hx hg
    have hs := hNonsep g n R x hx (hDom C₃ (R+1) (R+1) n g h₃ le_rfl (by omega) hg)
    have hpow := retained_power_mono h₃ (le_refl (R+1))
      (Nat.mul_le_mul_right (R+1) h₃) (Nat.mul_pos (by omega) (by omega))
    exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) (exp_pos _).le)
  · intro R n g e x hx hg δ a₀ error weight
    obtain ⟨_,hδ,_,_,hH,ha⟩ := endpoint_local_conditions e
    have he := hEnd R n g e x hx (hDom C₂ (R+1) (R+1) n g h₂ le_rfl (by omega) hg)
    have hcost := (hCost₂ R δ e.val.2.val.1 (R+1) le_rfl hδ hH).trans
      (retained_power_mono hD₂ (le_refl (R+1)) (Nat.mul_le_mul_right (R+1) hD₂) (Nat.mul_pos (by omega) (by omega)))
    have hOut : a₀+(R-δ)+1 ≤ R+2 := by dsimp only [a₀,δ]; omega
    refine ⟨ha,?_,?_⟩
    · refine he.trans ?_
      let w := (n+1:ℝ)^(a₀+(R-δ)+1)/(g:ℝ)^(R+1)
      change w * endpointCost B c' e * _ * exp x ≤ w * weight
      calc
        _ = w*(endpointCost B c' e*(1+x)^(2*R+2)*exp x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost (by positivity))
            (exp_pos _).le) (by dsimp only [w]; positivity)
    · exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hOut) (by positivity))
        (by dsimp only [weight]; positivity)

end WP.V5.Spectral.RetainedProof
