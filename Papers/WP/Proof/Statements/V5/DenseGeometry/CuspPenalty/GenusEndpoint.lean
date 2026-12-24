import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusAllocations
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointProof
import Papers.WP.Proof.Coefficients.V5StableParentProfile.ParentRatio

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WP.V5.DenseGeometry.GenusBridge
open Set WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.StableParentProfile

/-- The SAME signed endpointFactor reduces to exactly R.11, with every
four/action/root normalization retained until the original Euler cancellation. -/
theorem endpoint_profile :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧ ∀ x ∈ Ioo x₀ xCritical,
      ∀ g h l v w N : ℕ, 2 ≤ g → 1 ≤ w → ∀ p : Fin w → ℕ, (∀i,1 ≤ p i) →
      g+l+v+w=h+N+(l+2*v+∑i,p i) → w ≤ totalComplexity w N p →
      (4 : ℝ)^(-(h : ℤ))*endpointFactor g w N p x ≤
        (4 : ℝ)^(l+2*v+∑i,p i)*C^(h+(l+2*v+∑i,p i)) *
          Real.rpow (1-x/xCritical)
            ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+(3/2 : ℝ)*(((∑i,p i : ℕ) : ℝ)-1)) := by
  obtain ⟨C,x₀,hC,hx0,hxc,hend⟩ := cusp_penalty_endpoint_proved
  refine ⟨C,x₀,hC,hx0,hxc,?_⟩
  intro x hx g h l v w N hg hw p hp hEuler hDw
  let r := l+2*v+∑i,p i
  let q := 2*(h+v)+∑i,p i
  have hwp := marking_sum_ge w p hp
  have hq : 1 ≤ q := by dsimp [q];omega
  have hParent : complexity g 1=2*g-1 := by unfold complexity;omega
  have hZ : (complexity g 1 : ℤ)-(totalComplexity w N p : ℤ)=((q-1 : ℕ) : ℤ) := by
    dsimp [q] at *
    unfold totalComplexity complexity at *
    omega
  have h4eq : -(h : ℤ)+((g : ℤ)-(N : ℤ))=((g-h-N : ℕ) : ℤ) := by omega
  have h4 : (4 : ℝ)^(-(h : ℤ))*(4 : ℝ)^((g : ℤ)-(N : ℤ)) ≤ (4 : ℝ)^r := by
    rw [←zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0),h4eq,zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by dsimp [r];omega)
  have hE := hend x hx h v (∑i,p i) r (by omega) (by dsimp [r];omega)
  have hxI : x ∈ Ico (0 : ℝ) xCritical := ⟨(hx0.trans hx.1).le,hx.2⟩
  have hρ : 0 < endpointRho x := r_pos _ (inverseY_branch x hxI).1
  have hζ : 0 < endpointZ x := Analysis.marked_Z_pos _ (inverseY_branch x hxI).1
  calc
    _ = ((4 : ℝ)^(-(h : ℤ))*(4 : ℝ)^((g : ℤ)-(N : ℤ))) *
        (endpointZ x^(q-1)*Real.rpow (endpointRho x) ((((∑i,p i : ℕ) : ℝ)-1)/2)) := by
      dsimp only [endpointFactor,endpointZ,endpointRho]
      rw [hZ,zpow_natCast]
      ring
    _ ≤ (4 : ℝ)^r *
        (C^(h+r)*Real.rpow (1-x/xCritical)
          ((5/2 : ℝ)*((h : ℝ)+(v : ℝ))+(3/2 : ℝ)*(((∑i,p i : ℕ) : ℝ)-1))) := by
      apply mul_le_mul h4 hE
      · exact mul_nonneg (pow_pos hζ _).le (Real.rpow_pos_of_pos hρ _).le
      · positivity
    _ = _ := by dsimp only [r];ring

lemma allocation_divisor_lower (l v w : ℕ) (p : Fin w → ℕ) :
    (l.factorial : ℝ) ≤ allocationDivisor l v w p := by
  have hf (k : ℕ) : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast (show 1 ≤ k.factorial by have hh := Nat.factorial_pos k;omega)
  have hpi : (1 : ℝ) ≤ ∏i,(p i).factorial := by
    have hn : 1 ≤ ∏i,(p i).factorial := Finset.one_le_prod (fun i (_ : i ∈ Finset.univ) =>
      show 1 ≤ (p i).factorial by have hh := Nat.factorial_pos (p i);omega)
    exact_mod_cast hn
  have hvw := one_le_mul_of_one_le_of_one_le (hf v) (hf w)
  have hvw2 := one_le_mul_of_one_le_of_one_le hvw (show (1 : ℝ) ≤ (2 : ℝ)^v from one_le_pow₀ (by norm_num))
  have hrest := one_le_mul_of_one_le_of_one_le hvw2 hpi
  calc
    _ = (l.factorial : ℝ)*1 := by ring
    _ ≤ (l.factorial : ℝ)*(((v.factorial : ℝ)*(w.factorial : ℝ)*(2 : ℝ)^v)*∏i,(p i).factorial) :=
      mul_le_mul_of_nonneg_left hrest (by positivity)
    _ = _ := by unfold allocationDivisor;ring

lemma physicalP_ge_one : 1 ≤ physicalP := by
  have hp : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hh : (1 : ℝ) ≤ Real.pi^2 := one_le_pow₀ hp
  unfold physicalP
  linarith

lemma budget_lower (l v w r : ℕ) (p : Fin w → ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x*(l.factorial : ℝ) ≤ physicalP^r*x*allocationDivisor l v w p := by
  have hd : 0 ≤ allocationDivisor l v w p := by unfold allocationDivisor;positivity
  calc
    _ ≤ x*allocationDivisor l v w p := mul_le_mul_of_nonneg_left (allocation_divisor_lower l v w p) hx
    _ ≤ physicalP^r*(x*allocationDivisor l v w p) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ physicalP^r from one_le_pow₀ physicalP_ge_one) (mul_nonneg hx hd)
    _ = _ := by ring

/-- One common base absorbs only actual fixed positive constants; the
finite exponent inequalities are elementary consequences of source topology. -/
lemma coarse_powers (B T M U E : ℝ) (hB : 4 ≤ B) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (hTB : T ≤ B) (hMB : M ≤ B) (hUB : U ≤ B) (hEB : E ≤ B)
    (h r d q l v w : ℕ) (hd : d ≤ 2*h+r) (hq : q ≤ 2*h+r)
    (hlv : l+v ≤ r) (hw : w ≤ r) :
    T^d*M^(l+v)*U^w*(4 : ℝ)^r*E^(h+r)*(2 : ℝ)^(d+q+w)*(3 : ℝ)^w ≤
      (B^9)^(r+h) := by
  have hB0 : 0 ≤ B := by linarith
  calc
    _ ≤ B^d*B^(l+v)*B^w*B^r*B^(h+r)*B^(d+q+w)*B^w := by gcongr <;> linarith
    _ = B^(2*d+l+v+3*w+2*r+h+q) := by simp only [pow_add,pow_mul];ring
    _ ≤ B^(9*(r+h)) := pow_le_pow_right₀ (by linarith) (by omega)
    _ = _ := by rw [pow_mul]

end WP.V5.DenseGeometry.GenusBridge
