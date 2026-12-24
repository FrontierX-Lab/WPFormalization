import Papers.WP.Proof.Analysis.V5Foundations.ActualStringTimeDefinitions
import Papers.WP.Proof.Analysis.BesselSignBounds
/-! Actual entire-X Taylor flow for every real parameter and every KW time. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsStringProof
open Set
open WP.V5.Task2.Foundations

lemma actual_X_taylor (k : ℕ) (Y : ℝ) :
    HasSum (fun j : ℕ => (iteratedDeriv (k+j) X 0).re*Y^j/(j.factorial:ℝ))
      ((iteratedDeriv k X (Y:ℂ)).re) := by
  have hs := (Complex.hasSum_taylorSeries_of_entire (iteratedDeriv_X_differentiable k) 0 (Y:ℂ)).mapL Complex.reCLM
  convert hs using 1 <;> simp only [Complex.reCLM_apply]
  funext j
  rw [iteratedDeriv_iterated_X]
  simp only [sub_zero,smul_eq_mul]
  have he : (j.factorial:ℂ)⁻¹*(Y:ℂ)^j = ((Y^j/(j.factorial:ℝ):ℝ):ℂ) := by
    push_cast
    ring
  rw [←mul_assoc,he,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Nat.add_comm]
  ring

lemma actual_X_jet_hasDerivAt (k : ℕ) (Y : ℝ) :
    HasDerivAt (fun t : ℝ => (iteratedDeriv k X (t:ℂ)).re)
      ((iteratedDeriv (k+1) X (Y:ℂ)).re) Y := by
  simpa only [iteratedDeriv_succ] using
    ((iteratedDeriv_X_differentiable k (Y:ℂ)).hasDerivAt.real_of_complex)

lemma initialKWTime_affine (x : ℝ) (k : ℕ) :
    initialKWTime x k = -(iteratedDeriv k X 0).re+
      (if k=0 then x else 0)+(if k=1 then 1 else 0) := by
  by_cases hk0 : k=0
  · subst k
    simp only [initialKWTime,ite_true,iteratedDeriv_zero,ite_eq_right (by omega : ¬(0:ℕ)=1),add_zero]
    change x = -(XR 0)+x
    rw [XR_zero]
    ring
  · by_cases hk1 : k=1
    · subst k
      simp only [initialKWTime,ite_eq_right hk0,ite_true,iteratedDeriv_one,add_zero]
      change 0 = -(a 0)+1
      rw [a_zero]
      ring
    · simp only [initialKWTime,ite_eq_right hk0,ite_eq_right hk1,add_zero]

lemma flowedKWTime_affine (x Y : ℝ) (k : ℕ) :
    flowedKWTime x Y k = -(iteratedDeriv k X (Y:ℂ)).re+
      (if k=0 then x else 0)+(if k=1 then 1 else 0) := by
  by_cases hk0 : k=0
  · subst k
    simp only [flowedKWTime,ite_true,iteratedDeriv_zero,ite_eq_right (by omega : ¬(0:ℕ)=1),add_zero]
    change x-XR Y = -(XR Y)+x
    ring
  · by_cases hk1 : k=1
    · subst k
      simp only [flowedKWTime,ite_eq_right hk0,ite_true,iteratedDeriv_one,add_zero]
      change 1-a Y = -(a Y)+1
      ring
    · simp only [flowedKWTime,ite_eq_right hk0,ite_eq_right hk1,add_zero]

lemma kw_time_hasSum (x Y : ℝ) (k : ℕ) :
    HasSum (fun j : ℕ => initialKWTime x (k+j)*Y^j/(j.factorial:ℝ))
      (flowedKWTime x Y k + if k=0 then Y else 0) := by
  have hs := (actual_X_taylor k Y).neg
  by_cases hk0 : k=0
  · subst k
    have hc := (hs.add (hasSum_ite_eq (0:ℕ) x)).add (hasSum_ite_eq (1:ℕ) Y)
    convert hc using 1
    · funext j
      rw [initialKWTime_affine]
      by_cases hj0 : j=0
      · subst j
        simp
      · by_cases hj1 : j=1
        · subst j
          simp
          ring
        · simp only [Nat.zero_add,ite_eq_right hj0,ite_eq_right hj1,add_zero]
          ring
    · rw [flowedKWTime_affine]
      simp
  · by_cases hk1 : k=1
    · subst k
      have hc := hs.add (hasSum_ite_eq (0:ℕ) (1:ℝ))
      convert hc using 1
      · funext j
        rw [initialKWTime_affine]
        by_cases hj : j=0
        · subst j
          simp
        · have h0 : ¬1+j=0 := by omega
          have h1 : ¬1+j=1 := by omega
          simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right hj,add_zero]
          ring
      · rw [flowedKWTime_affine]
        simp
    · convert hs using 1
      · funext j
        rw [initialKWTime_affine]
        have h0 : ¬k+j=0 := by omega
        have h1 : ¬k+j=1 := by omega
        simp only [ite_eq_right h0,ite_eq_right h1,add_zero]
        ring
      · rw [flowedKWTime_affine]
        simp only [ite_eq_right hk0,ite_eq_right hk1,add_zero]

lemma kw_time_hasDerivAt (x Y : ℝ) (k : ℕ) :
    HasDerivAt (fun t => flowedKWTime x t k)
      (flowedKWTime x Y (k+1) - if k=0 then 1 else 0) Y := by
  have hd := (((actual_X_jet_hasDerivAt k Y).neg).add_const (if k=0 then x else 0)).add_const
    (if k=1 then (1:ℝ) else 0)
  have he : (fun t => flowedKWTime x t k) =
      (fun t : ℝ => -(iteratedDeriv k X (t:ℂ)).re+(if k=0 then x else 0)+(if k=1 then 1 else 0)) :=
    funext (fun t => flowedKWTime_affine x t k)
  rw [he]
  convert hd using 1
  rw [flowedKWTime_affine]
  by_cases hk : k=0
  · subst k
    simp
  · have h0 : ¬k+1=0 := by omega
    have h1 : ¬k+1=1 := by omega
    simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right hk,add_zero,sub_zero]

theorem kw_time_flow_proved (x Y : ℝ) (k : ℕ) :
    HasSum (fun j : ℕ => initialKWTime x (k+j)*Y^j/(j.factorial:ℝ))
      (flowedKWTime x Y k + if k=0 then Y else 0) ∧
    HasDerivAt (fun t => flowedKWTime x t k)
      (flowedKWTime x Y (k+1) - if k=0 then 1 else 0) Y :=
  ⟨kw_time_hasSum x Y k,kw_time_hasDerivAt x Y k⟩

end WP.V5.FoundationsStringProof
