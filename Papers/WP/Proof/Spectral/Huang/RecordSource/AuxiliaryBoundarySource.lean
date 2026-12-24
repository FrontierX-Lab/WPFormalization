import Papers.WP.Proof.Spectral.Huang.RecordSource.NonseparatingVolumeInputs
import Papers.WP.Proof.Spectral.Huang.RecordSource.GradedShiftedSource
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.FixedCuspStepLimit
import Papers.WP.Proof.HigherOrder.V5SingleWeightRemainderAlgebra
import Papers.WP.Proof.Volumes.BoundaryPolynomial

/-! Auxiliary boundary expansion and predecessor thresholds in J.5(a). -/

noncomputable section
set_option autoImplicit false
universe u v

namespace WP.V5.Spectral.RecordsProof

open WP WP.External WP.HigherOrder Filter Real Finset
open WP.V5.Spectral.RetainedProof
open scoped Topology

/-- Huang's source genus threshold remains strict after every retained
genus shift. The handle predecessor stays at genus at least three. -/
theorem source_auxiliary_predecessor_threshold (c₀ : ℕ) (_hc : 600 < c₀) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (t J p n H g : ℕ), 1 ≤ t → J ≤ t → p ≤ n+3*t →
      H ≤ t → (C*t)^C*(n+1) ≤ g →
      500*(p+J+2)*(c₀*(J+1))^c₀ < g-H ∧ 3 ≤ g-H-1 := by
  let c := 1000+c₀
  let C := 2*c+8
  refine ⟨C,by omega,?_⟩
  intro t J p n H g ht hJ hp hH hg
  let z := c*(J+1)
  let A := (C-1)*t
  let M := A^(C-1)*(n+1)
  have hz : 1 ≤ z := Nat.mul_pos (by unfold c; omega) (Nat.succ_pos J)
  have hA₅ : t+4 ≤ A := by
    unfold A C c
    have h : 7 ≤ 2*(1000+c₀)+8-1 := by omega
    have hAt := Nat.mul_le_mul_right t h
    omega
  have hA : 1 ≤ A := by omega
  have hz₀ : c₀*(J+1) ≤ z := Nat.mul_le_mul_right _ (by omega)
  have hPN : p+J+2 ≤ 2*(J+1)*(p+1) := by
    nlinarith
  have hSource : 500*(p+J+2)*(c₀*(J+1))^c₀ ≤ z^c*(p+1) := by
    have h : 500*(p+J+2) ≤ z*(p+1) := by
      calc
        _ ≤ 500*(2*(J+1)*(p+1)) := Nat.mul_le_mul_left _ hPN
        _ = (1000*(J+1))*(p+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hs := Nat.mul_le_mul h (Nat.pow_le_pow_left hz₀ c₀)
    calc
      _ ≤ (z*(p+1))*z^c₀ := hs
      _ = z^(c₀+1)*(p+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hz (by omega))
  have hAux := source_auxiliary_threshold c (C-1) t J p n (by omega) (by omega)
    (by omega) ht hJ hp
  have hSmall : z^c*(p+1) ≤ M := by exact_mod_cast hAux
  have hM : t+4 ≤ M := by
    have hpw : A ≤ A^(C-1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right hA (by omega : 1 ≤ C-1)
    exact hA₅.trans (hpw.trans (by
      simpa only [mul_one] using Nat.mul_le_mul_left (A^(C-1)) (Nat.le_add_left 1 n)))
  have hG : 2*M ≤ g := by
    apply le_trans _ hg
    have hP : A^(C-1) ≤ (C*t)^(C-1) :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
    have hCt : 2 ≤ C*t := by
      exact (show 2 ≤ C by omega).trans (by
        simpa only [mul_one] using Nat.mul_le_mul_left C ht)
    calc
      _ = (2*A^(C-1))*(n+1) := by unfold M; ring
      _ ≤ ((C*t)*(C*t)^(C-1))*(n+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hCt hP)
      _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ C)]
  have h₁ := hSource.trans hSmall
  omega

private theorem graded_quotient_coefficients
    (B D N : PowerSeries ℝ) (hBD : B*D=N) (hD0 : PowerSeries.constantCoeff D = 1)
    (q : ℕ) (A W E : ℝ) (hA : 1 ≤ A) (hW : 1 ≤ W) (hE : 0 ≤ E)
    (hD : ∀ i ≤ q, |PowerSeries.coeff i D| ≤ A^i)
    (hN : ∀ i ≤ q, |PowerSeries.coeff i N| ≤ A^i*W^i*E) :
    ∀ i ≤ q, |PowerSeries.coeff i B| ≤ (((q+1:ℕ):ℝ)*A)^i*W^i*E := by
  let M : ℝ := ((q+1:ℕ):ℝ)*A
  have hM : A ≤ M := le_mul_of_one_le_left (zero_le_one.trans hA) (by exact_mod_cast Nat.succ_pos q)
  have hMp : 0 ≤ M := (zero_le_one.trans hA).trans hM
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hC := congrArg (PowerSeries.coeff k) hBD
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff,hD0,mul_one] at hC
    have hEq : PowerSeries.coeff k B = PowerSeries.coeff k N -
        ∑ i ∈ Finset.range k, PowerSeries.coeff i B * PowerSeries.coeff (k-i) D := by linarith
    by_cases hk0 : k = 0
    · subst k
      simpa only [hEq,Finset.sum_range_zero,sub_zero,pow_zero,one_mul] using hN 0 hk
    have hPow (i : ℕ) (hi : i < k) : M^i*A^(k-i) ≤ A*M^(k-1) := by
      have hsub : k-i-1+1 = k-i := by omega
      calc
        _ = M^i*(A*A^(k-i-1)) := by rw [←pow_succ',hsub]
        _ ≤ M^i*(A*M^(k-i-1)) := by gcongr
        _ = A*(M^i*M^(k-i-1)) := by ring
        _ = _ := by rw [←pow_add,show i+(k-i-1)=k-1 by omega]
    have hTop := (hN k hk).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simpa only [pow_zero,one_mul,Nat.sub_zero] using hPow 0 (Nat.pos_of_ne_zero hk0)) (pow_nonneg (zero_le_one.trans hW) _)) hE)
    have hTerms : ∀ i ∈ Finset.range k,
        |PowerSeries.coeff i B * PowerSeries.coeff (k-i) D| ≤ A*M^(k-1)*W^k*E := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [abs_mul]
      calc
        _ ≤ (M^i*W^i*E)*A^(k-i) := mul_le_mul (ih i hi' (hi'.le.trans hk)) (hD _ (by omega))
          (abs_nonneg _) (by positivity)
        _ = (M^i*A^(k-i))*W^i*E := by ring
        _ ≤ A*M^(k-1)*W^k*E := mul_le_mul_of_nonneg_right
          (mul_le_mul (hPow i hi') (pow_le_pow_right₀ hW hi'.le) (pow_nonneg (zero_le_one.trans hW) _)
            (by positivity)) hE
    rw [hEq]
    calc
      _ ≤ |PowerSeries.coeff k N| +
          ∑ i ∈ Finset.range k, |PowerSeries.coeff i B * PowerSeries.coeff (k-i) D| :=
        (abs_sub _ _).trans (add_le_add_right (abs_sum_le_sum_abs _ _) _)
      _ ≤ A*M^(k-1)*W^k*E + ∑ _i ∈ Finset.range k,A*M^(k-1)*W^k*E :=
        add_le_add hTop (Finset.sum_le_sum hTerms)
      _ = ((k:ℝ)+1)*A*M^(k-1)*W^k*E := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
      _ ≤ M*M^(k-1)*W^k*E := by
        have hkk : (k:ℝ)+1 ≤ ((q+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hk
        dsimp only [M]
        gcongr
      _ = _ := by rw [←pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]

private def normalizedBoundaryStep {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (p ell : ℕ) (x : Fin ell → ℝ) (g : ℕ) : ℝ :=
  (8*Real.pi^2)*(g:ℝ)*sourceShiftedRatio G (p+1) 0 1 ell x g

private def normalizedBoundaryStepSeries {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (p ell : ℕ) (x : Fin ell → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (sourceShiftedCoefficient G (p+1) 0 1 ell x)

private def gradedBoundaryScale (C p q : ℕ) : ℝ :=
  128*(p+2:ℕ)*((C*(q+2):ℕ):ℝ)^C

private theorem normalized_boundary_step_estimates
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℕ, 2≤C ∧ ∀ (p ell q : ℕ) (x : Fin ell → ℝ), 1≤p → ell≤p → (∀ i, 0≤x i) →
      let A := gradedBoundaryScale C p q
      let W := (1+∑ i,x i)^2
      let E := Real.exp ((∑ i,x i)/2)
      let F := normalizedBoundaryStepSeries G p ell x
      (∀ i≤q, |PowerSeries.coeff i F| ≤ A^i*W^i*E) ∧
      ∀ (g k : ℕ), 0<g → A ≤ g → 1≤k → k≤q →
        |normalizedBoundaryStep G p ell x g - truncationValue F k (1/(g:ℝ))| ≤ A^k/(g:ℝ)^k*W^k*E := by
  obtain ⟨C,hC,hSource⟩ := source_graded_shifted_volume G
  refine ⟨C,hC,?_⟩
  intro p ell q x hp hell hx
  let A := gradedBoundaryScale C p q
  let W := (1+∑ i,x i)^2
  let E := Real.exp ((∑ i,x i)/2)
  let F := normalizedBoundaryStepSeries G p ell x
  let A₀ (k : ℕ) := ((C*(k+2):ℕ):ℝ)^C*((p:ℝ)+2)
  have hA₀ (k : ℕ) : 0 ≤ A₀ k := by dsimp [A₀]; positivity
  have hA : A = 128*A₀ q := by simp only [A,gradedBoundaryScale,A₀,Nat.cast_add,Nat.cast_ofNat]; ring
  have hMono {i j : ℕ} (hij : i≤j) : A₀ i ≤ A₀ j := by
    unfold A₀
    gcongr
  have hA_le : A₀ q ≤ A := by rw [hA]; linarith [hA₀ q]
  have hW : 0 ≤ W := sq_nonneg _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨?_,?_⟩
  · intro i hi
    have h := (hSource q 0 1 (p+1) ell x (by decide) (by omega) (by omega) hx).2 i hi
    have hAeq : A₀ q ^ i * W^i * E =
        ((↑(p+1)+1:ℝ)^i)*((↑(C*(q+2)):ℝ)^(C*i))*(1+∑ j,x j)^(2*i)*E := by
      simp only [A₀,W,pow_mul,mul_pow,Nat.cast_add,Nat.cast_one]
      ring
    have hCanon : |PowerSeries.coeff i F| ≤ A₀ q ^ i * W^i * E := by
      rw [hAeq]
      simpa only [F,normalizedBoundaryStepSeries,PowerSeries.coeff_mk,Nat.mul_zero,add_zero,
        show q+0+1+1 = q+2 by omega] using h
    exact hCanon.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hA₀ q) hA_le _) (pow_nonneg hW _)) hE)
  · intro g k hg hG hk hK
    have hg₀ : 0 < (g:ℝ) := Nat.cast_pos.mpr hg
    let J := k-1
    have hJ : J+1 = k := by omega
    have hA_J : A₀ J ≤ A₀ q := hMono (by omega)
    have hTh := hA_J.trans (hA_le.trans hG)
    have hnR : ((↑(p+1):ℝ)+1) = (p:ℝ)+2 := by push_cast; ring
    have hUse := (hSource J 0 1 (p+1) ell x (by decide) (by omega) (by omega) hx).1 g (by
      simpa only [A₀,hnR,Nat.mul_zero,add_zero,show J+0+1+1=J+2 by omega] using hTh)
    let R := sourceShiftedRatio G (p+1) 0 1 ell x g
    let S := truncationValue F k (1/(g:ℝ))
    let K := (8*Real.pi^2)*(g:ℝ)
    have hKpos : 0 < K := by unfold K; positivity
    have hS : S = ∑ i∈Finset.range (J+1),sourceShiftedCoefficient G (p+1) 0 1 ell x i/(g:ℝ)^i := by
      simp only [S,F,normalizedBoundaryStepSeries,truncationValue,PowerSeries.coeff_mk,div_pow,one_pow,hJ]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hsrc : |R-K⁻¹*S| ≤ A₀ J^k/(g:ℝ)^(k+1)*W^k*E := by
      have he : A₀ J^k/(g:ℝ)^(k+1)*W^k*E =
          (1/(g:ℝ)^(1+J+1))*(((p+1:ℕ):ℝ)+1)^(J+1)*
           ((C*(J+0+1+1):ℕ):ℝ)^(C*(J+1))*(1+∑ i,x i)^(2*J+2)*E := by
        rw [hnR,show J+0+1+1=J+2 by omega,show 1+J+1=k+1 by omega,show 2*J+2=2*k by omega,hJ]
        simp only [A₀,W,pow_mul,mul_pow]
        ring
      rw [he,hS]
      simpa only [R,K,E,pow_one] using hUse
    change |K*R-S| ≤ _
    have hMul : |K*R-S| = K*|R-K⁻¹*S| := by
      calc
        _ = |K*(R-K⁻¹*S)| := congrArg abs (by field_simp [hKpos.ne'])
        _ = _ := by rw [abs_mul,abs_of_pos hKpos]
    calc
      _ = K*|R-K⁻¹*S| := hMul
      _ ≤ K*(A₀ J^k/(g:ℝ)^(k+1)*W^k*E) := mul_le_mul_of_nonneg_left hsrc hKpos.le
      _ = (8*Real.pi^2)*(A₀ J^k/(g:ℝ)^k*W^k*E) := by
        simp only [K,pow_succ (g:ℝ) k]
        field_simp [hg₀.ne']
      _ ≤ A^k/(g:ℝ)^k*W^k*E := by
        have h128 : (8*Real.pi^2) ≤ (128:ℝ)^k := by
          have hpi := Real.pi_lt_four
          have hh : (8*Real.pi^2) ≤ 128 := by nlinarith [Real.pi_pos]
          exact hh.trans (by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤128) hk)
        have hFrac := div_le_div_of_nonneg_right (pow_le_pow_left₀ (hA₀ J) hA_J k)
          (pow_nonneg hg₀.le k)
        have hWe := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFrac (pow_nonneg hW k)) hE
        calc
          _ ≤ (128:ℝ)^k*(A₀ q^k/(g:ℝ)^k*W^k*E) :=
            mul_le_mul h128 hWe (by positivity) (by positivity)
          _ = _ := by
            have hScale : A^k = (128:ℝ)^k*A₀ q^k := by rw [hA]; exact mul_pow _ _ _
            rw [hScale]
            ring

private theorem graded_quotient_remainder
    (B D N : PowerSeries ℝ) (hBD : B*D=N)
    (q : ℕ) (hq : 1≤q) (d n A W E h : ℝ)
    (hd : 1/2 ≤ d) (hA : 1≤A) (hW : 1≤W) (hE : 0≤E) (hh : 0<h)
    (hCoef : ∀ i<q, |PowerSeries.coeff i B| ≤ (((q+1:ℕ):ℝ)*A)^i*W^i*E)
    (hDen : ∀ k, 1≤k → k≤q → |d-truncationValue D k (1/h)| ≤ A^k/h^k)
    (hNum : |n-truncationValue N q (1/h)| ≤ A^q/h^q*W^q*E) :
    |n/d-truncationValue B q (1/h)| ≤
      2*((q+1:ℕ):ℝ)*(((q+1:ℕ):ℝ)*A)^q/h^q*W^q*E := by
  let M : ℝ := ((q+1:ℕ):ℝ)*A
  let T := truncationValue B q (1/h)
  let e (i : ℕ) := W^i*E
  let S := M^q/h^q
  have hW₀ : 0≤W := zero_le_one.trans hW
  have hA₀ : 0≤A := zero_le_one.trans hA
  have hle : A≤M := le_mul_of_one_le_left hA₀ (by exact_mod_cast Nat.succ_pos q)
  have hM : 0≤M := hA₀.trans hle
  have hS : 0≤S := by unfold S; positivity
  have hDen' (k : ℕ) (hk : 1≤k) (hK : k≤q) :
      |d-truncationValue D k (1/h)| ≤ (1:ℝ)*M^k/h^k := by
    rw [one_mul]
    exact (hDen k hk hK).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hA₀ hle _) (pow_nonneg hh.le _))
  have hCoef' (i : ℕ) (hi : i<q) : |PowerSeries.coeff i B| ≤ e i*M^i := by
    convert hCoef i hi using 1
    unfold e M
    ring
  have hprod := WP.HigherOrder.V5.product_remainder_single_weight_uniform T d B D q hq
    M h |d| 0 e (fun _ => 1) hM hh (abs_nonneg _) le_rfl (fun i => by positivity)
    (fun _ => zero_le_one) le_rfl (by simp [T]) hCoef' hDen'
  have hprod' : |T*d-truncationValue N q (1/h)| ≤ S*((q:ℝ)*(W^q*E)) := by
    rw [hBD,zero_mul,zero_add] at hprod
    simp only [mul_one] at hprod
    refine hprod.trans (mul_le_mul_of_nonneg_left ?_ hS)
    calc
      _ ≤ ∑ _i ∈ Finset.range q,W^q*E := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW (Finset.mem_range.mp hi).le) hE
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hnum' : |n-truncationValue N q (1/h)| ≤ S*W^q*E :=
    hNum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hA₀ hle _) (pow_nonneg hh.le _))
      (pow_nonneg hW₀ _)) hE)
  have htotal : |n-T*d| ≤ ((q+1:ℕ):ℝ)*S*W^q*E := by
    have he : n-T*d = (n-truncationValue N q (1/h))-(T*d-truncationValue N q (1/h)) := by ring
    rw [he]
    exact ((abs_sub _ _).trans (add_le_add hnum' hprod')).trans_eq (by push_cast; ring)
  have hd₀ : 0 < d := by linarith
  have he : n/d-T = (n-T*d)/d := by field_simp [hd₀.ne']
  change |n/d-T| ≤ _
  rw [he,abs_div,abs_of_pos hd₀]
  calc
    _ ≤ (((q+1:ℕ):ℝ)*S*W^q*E)/d := div_le_div_of_nonneg_right htotal hd₀.le
    _ ≤ (((q+1:ℕ):ℝ)*S*W^q*E)/(1/2) := div_le_div_of_nonneg_left (by positivity)
      (by norm_num) hd
    _ = _ := by unfold S M; ring

/-- The unshifted original boundary WP volume ratio with the prescribed zero
slots and physical positive-length slots. Its denominator has no shift. -/
def sourceAuxBoundaryRatio {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (p ell : ℕ) (x : Fin ell → ℝ) (g : ℕ) : ℝ :=
  wpVolume G g (p-ell+ell) (carrierBoundaryLengths (p-ell) x)/cuspVolume G g p

/-- The canonical unshifted coefficients use only the original actual ratio. -/
def sourceAuxBoundaryCoefficient {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (p ell : ℕ) (x : Fin ell → ℝ) : ℕ → ℝ :=
  inverseLimitCoefficient (sourceAuxBoundaryRatio G p ell x) (fun g => (g:ℝ))

private theorem source_zero_boundary_step {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (p g : ℕ) (x₀ : Fin 0 → ℝ) :
    normalizedBoundaryStep G p 0 x₀ g = (8*Real.pi^2)*(g:ℝ)*cuspVolume G g p/cuspVolume G g (p+1) := by
  have hZ : carrierBoundaryLengths p x₀ = (fun _ : Fin (p+0) => 0) := by
    funext i
    exact Fin.addCases (fun j => by simp only [carrierBoundaryLengths,Fin.append_left])
      (fun j => Fin.elim0 j) i
  change (8*Real.pi^2)*(g:ℝ)*(wpVolume G g (p+0) (carrierBoundaryLengths p x₀)/cuspVolume G g (p+1)) = _
  rw [hZ]
  exact (mul_div_assoc _ _ _).symm

private theorem source_zero_boundary_series_constant {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (p : ℕ) (x₀ : Fin 0 → ℝ) :
    PowerSeries.constantCoeff (normalizedBoundaryStepSeries G p 0 x₀) = 1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff,normalizedBoundaryStepSeries,PowerSeries.coeff_mk,
    sourceShiftedCoefficient,localShiftedCoefficient,inverseLimitCoefficient_eq]
  simp only [Fin.sum_univ_zero,pow_zero,pow_one,one_mul,sub_zero,add_zero]
  change limUnder atTop (fun i => normalizedBoundaryStep G p 0 x₀ (i+3)) = 1
  simp only [source_zero_boundary_step]
  exact ((WP.V5.Spectral.LeadingPantsVolumeProof.fixed_inverse_cusp_step_tendsto G p).comp
    (tendsto_add_atTop_nat 3)).limUnder_eq

private theorem source_boundary_step_quotient {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (p ell g : ℕ) (x : Fin ell → ℝ) (x₀ : Fin 0 → ℝ)
    (hg : 0<g) (hd : 0<normalizedBoundaryStep G p 0 x₀ g) :
    normalizedBoundaryStep G p ell x g / normalizedBoundaryStep G p 0 x₀ g =
      sourceAuxBoundaryRatio G p ell x g := by
  have hP : cuspVolume G g p ≠ 0 := by
    intro he
    rw [source_zero_boundary_step,he,mul_zero,zero_div] at hd
    exact (lt_irrefl 0) hd
  have hP' : cuspVolume G g (p+1) ≠ 0 := by
    intro he
    rw [source_zero_boundary_step,he,div_zero] at hd
    exact (lt_irrefl 0) hd
  rw [source_zero_boundary_step]
  let K := (8*Real.pi^2)*(g:ℝ)
  let V := wpVolume G g (p-ell+ell) (carrierBoundaryLengths (p-ell) x)
  change (K*(V/cuspVolume G g (p+1)))/(K*cuspVolume G g p/cuspVolume G g (p+1)) = V/cuspVolume G g p
  have hK : K ≠ 0 := by unfold K; positivity
  field_simp [hP,hP',hK]

private theorem graded_boundary_scale_to_printed (c p q : ℕ) (hq : 1 ≤ q) :
    let C := 2051+3*c
    2*((q+1:ℕ):ℝ)*(((q+1:ℕ):ℝ)*gradedBoundaryScale c p q) ≤
      ((C*q:ℕ):ℝ)^C*((p+1:ℕ):ℝ) := by
  dsimp only
  let C := 2051+3*c
  let Q := ((C*q:ℕ):ℝ)
  have hqR : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hQbase : c*(q+2) ≤ C*q := by
    apply (Nat.mul_le_mul_left c (by omega : q+2≤3*q)).trans
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold C; omega)
  have hP : (p:ℝ)+2≤2*((p:ℝ)+1) := by linarith [show (0:ℝ)≤p from Nat.cast_nonneg p]
  have hQ : (q:ℝ) ≤ Q := by
    change (q:ℝ) ≤ ((C*q:ℕ):ℝ)
    exact_mod_cast (show q≤C*q from by
      simpa only [one_mul] using Nat.mul_le_mul_right q (show 1≤C by unfold C; omega))
  have hQlarge : 2048 ≤ Q := by
    change (2048:ℝ) ≤ ((C*q:ℕ):ℝ)
    exact_mod_cast (show 2048≤C*q from (show 2048≤C by unfold C; omega).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left C hq))
  have hK : (2048:ℝ)*(q:ℝ)^2 ≤ Q^3 := by
    calc
      _ ≤ Q*Q^2 := mul_le_mul hQlarge (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _)
        (by positivity) (by unfold Q; positivity)
      _ = _ := by ring
  change _ ≤ Q^C*((p+1:ℕ):ℝ)
  calc
    _ = (256:ℝ)*((q:ℝ)+1)^2*((p:ℝ)+2)*((c*(q+2):ℕ):ℝ)^c := by
      simp only [gradedBoundaryScale,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      ring
    _ ≤ (256:ℝ)*(2*(q:ℝ))^2*(2*((p:ℝ)+1))*Q^c := by
      gcongr
      · linarith
      · change ((c*(q+2):ℕ):ℝ) ≤ ((C*q:ℕ):ℝ)
        exact_mod_cast hQbase
    _ = ((2048:ℝ)*(q:ℝ)^2)*Q^c*((p+1:ℕ):ℝ) := by push_cast; ring
    _ ≤ Q^3*Q^c*((p+1:ℕ):ℝ) := by gcongr
    _ ≤ _ := by
      rw [←pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by unfold C; omega)) (by positivity)

/-- The auxiliary ratio and every coefficient in J.5(a), with the exact
linear cusp threshold of Huang Lemma 4.1. The proof divides the two
normalized J.11 expansions with the common original denominator.
Physical boundary lengths do not enter any genus threshold. -/
theorem source_auxiliary_boundary_expansion
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℕ, 2≤C ∧ ∀ (p ell : ℕ) (x : Fin ell → ℝ), 1≤p → ell≤p → (∀ i, 0≤x i) →
      let X := ∑ i,x i
      (∀ (J g : ℕ), ((C*(J+1):ℕ):ℝ)^C*((p+1:ℕ):ℝ) ≤ g →
        |sourceAuxBoundaryRatio G p ell x g -
          ∑ j ∈ Finset.range (J+1), sourceAuxBoundaryCoefficient G p ell x j/(g:ℝ)^j| ≤
          (1/(g:ℝ)^(J+1))*((p+1:ℕ):ℝ)^(J+1)*
            ((C*(J+1):ℕ):ℝ)^(C*(J+1))*(1+X)^(2*J+2)*Real.exp (X/2)) ∧
      ∀ j : ℕ, |sourceAuxBoundaryCoefficient G p ell x j| ≤
        ((p+1:ℕ):ℝ)^j*((C*(j+1):ℕ):ℝ)^(C*j)*(1+X)^(2*j)*Real.exp (X/2) := by
  obtain ⟨c,hc,hSource⟩ := normalized_boundary_step_estimates G
  let C := 2051+3*c
  refine ⟨C,by omega,?_⟩
  intro p ell x hp hell hx
  let x₀ : Fin 0 → ℝ := Fin.elim0
  let D := normalizedBoundaryStepSeries G p 0 x₀
  let N := normalizedBoundaryStepSeries G p ell x
  let B := N*D⁻¹
  let X := ∑ i,x i
  let W := (1+X)^2
  let E := Real.exp (X/2)
  let A q := gradedBoundaryScale c p q
  let K q := ((C*q:ℕ):ℝ)^C*((p+1:ℕ):ℝ)
  have hD0 : PowerSeries.constantCoeff D = 1 := source_zero_boundary_series_constant G p x₀
  have hBD : B*D = N := by unfold B; rw [mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hD0]),mul_one]
  have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => hx i
  have hW : 1 ≤ W := by
    change 1 ≤ (1+X)^2
    exact one_le_pow₀ (by linarith)
  have hE : 0 < E := Real.exp_pos _
  have hA (q : ℕ) : 1 ≤ A q := by
    have hBase : (1:ℝ) ≤ ((c*(q+2):ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ c*(q+2) by nlinarith)
    exact one_le_mul_of_one_le_of_one_le (by
      have hpR : (1:ℝ) ≤ ((p+2:ℕ):ℝ) := by exact_mod_cast (show 1≤p+2 by omega)
      exact one_le_mul_of_one_le_of_one_le (by norm_num) hpR) (one_le_pow₀ hBase)
  have hScale {q : ℕ} (hq : 1≤q) : 2*((q+1:ℕ):ℝ)*(((q+1:ℕ):ℝ)*A q) ≤ K q :=
    graded_boundary_scale_to_printed c p q hq
  have hDen (q : ℕ) := hSource p 0 q x₀ hp (by omega) (fun i => Fin.elim0 i)
  have hNum (q : ℕ) := hSource p ell q x hp hell hx
  have hDenCoef (q : ℕ) (i : ℕ) (hi : i≤q) : |PowerSeries.coeff i D| ≤ (A q)^i := by
    simpa only [D,A,Fin.sum_univ_zero,add_zero,one_pow,zero_div,Real.exp_zero,mul_one] using (hDen q).1 i hi
  have hCoef (q i : ℕ) (hi : i≤q) :
      |PowerSeries.coeff i B| ≤ (((q+1:ℕ):ℝ)*A q)^i*W^i*E :=
    graded_quotient_coefficients B D N hBD hD0 q (A q) W E (hA q) hW hE.le
      (hDenCoef q) (hNum q).1 i hi
  have hErr (q g : ℕ) (hq : 1≤q) (hg : K q≤g) :
      0 < (g:ℝ) ∧
      |sourceAuxBoundaryRatio G p ell x g - truncationValue B q (1/(g:ℝ))| ≤
        (K q)^q/(g:ℝ)^q*W^q*E := by
    let M := ((q+1:ℕ):ℝ)*A q
    let d := normalizedBoundaryStep G p 0 x₀ g
    let n := normalizedBoundaryStep G p ell x g
    have hqpos : 1≤((q+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos q
    have hM : A q≤M := le_mul_of_one_le_left (zero_le_one.trans (hA q)) hqpos
    have hM₀ : 0≤M := (zero_le_one.trans (hA q)).trans hM
    have hBig : 2*A q ≤ (g:ℝ) := by
      apply le_trans _ ((hScale hq).trans hg)
      calc
        _ ≤ 2*M := mul_le_mul_of_nonneg_left hM (by norm_num)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hM₀ hqpos) (by norm_num)
    have hg₀ : 0<(g:ℝ) := by linarith [hA q]
    have hgN : 0<g := Nat.cast_pos.mp hg₀
    have hAg : A q≤g := by linarith [hA q]
    have hDerr (k : ℕ) (hk : 1≤k) (hK : k≤q) : |d-truncationValue D k (1/(g:ℝ))| ≤ (A q)^k/(g:ℝ)^k := by
      simpa only [d,D,A,Fin.sum_univ_zero,add_zero,one_pow,zero_div,Real.exp_zero,mul_one]
        using (hDen q).2 g k hgN hAg hk hK
    have hd₀ : 1/2 ≤ d := by
      have hd := hDerr 1 le_rfl hq
      have htrunc : truncationValue D 1 (1/(g:ℝ)) = 1 := by
        simp only [truncationValue,Finset.sum_range_one,pow_zero,mul_one,
          PowerSeries.coeff_zero_eq_constantCoeff,hD0]
      rw [htrunc,pow_one,pow_one] at hd
      have hb : A q/(g:ℝ)≤1/2 := (div_le_iff₀ hg₀).mpr (by linarith)
      have hn := abs_le.mp (hd.trans hb)
      linarith
    have hRatio := source_boundary_step_quotient G p ell g x x₀ hgN (show 0<d by linarith)
    have h := graded_quotient_remainder B D N hBD q hq d n (A q) W E g hd₀ (hA q) hW hE.le hg₀
      (fun i hi=>hCoef q i hi.le) hDerr ((hNum q).2 g q hgN hAg hq le_rfl)
    change n/d = _ at hRatio
    rw [hRatio] at h
    refine ⟨hg₀,h.trans ?_⟩
    have hQ : 2*((q+1:ℕ):ℝ) ≤ (2*((q+1:ℕ):ℝ))^q := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤2*((q+1:ℕ):ℝ)) hq
    have hR : 2*((q+1:ℕ):ℝ)*M^q ≤ (K q)^q := by
      calc
        _ ≤ (2*((q+1:ℕ):ℝ))^q*M^q := mul_le_mul_of_nonneg_right hQ (pow_nonneg hM₀ q)
        _ = (2*((q+1:ℕ):ℝ)*M)^q := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by positivity) hM₀) (hScale hq) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hR (pow_nonneg hg₀.le _)) (by positivity : 0≤W^q)) hE.le
  have hExp : HasInversePowerExpansion (sourceAuxBoundaryRatio G p ell x) (fun g=>(g:ℝ))
      (fun j=>PowerSeries.coeff j B) := by
    intro J
    let q := J+1
    have hq : 1≤q := Nat.succ_pos _
    have hK : 0<K q := by
      unfold K
      have hP : 0 < ((C*q:ℕ):ℝ) := by exact_mod_cast (show 0<C*q by unfold C; positivity)
      positivity
    obtain ⟨m,hm⟩ := exists_nat_gt (K q)
    refine ⟨(K q)^q*W^q*E,by positivity,m,fun g hg=>?_⟩
    have hb : K q≤(g:ℝ) := hm.le.trans (by exact_mod_cast hg)
    obtain ⟨hG,hErr⟩ := hErr q g hq hb
    refine ⟨hG,?_⟩
    have hTr : truncationValue B q (1/(g:ℝ)) =
        ∑ j ∈ Finset.range (J+1), PowerSeries.coeff j B/(g:ℝ)^j := by
      simp only [truncationValue,div_eq_mul_inv,one_mul,inv_pow,q]
    rw [hTr] at hErr
    calc
      _ ≤ (K q)^q/(g:ℝ)^q*W^q*E := hErr
      _ = _ := by change _ = _/(g:ℝ)^q; ring
  have hIdent : sourceAuxBoundaryCoefficient G p ell x = fun j=>PowerSeries.coeff j B :=
    inverseLimitCoefficient_eq_of_expansion _ _ _ tendsto_natCast_atTop_atTop hExp
  rw [hIdent]
  refine ⟨?_,?_⟩
  · intro J g hg
    have h := (hErr (J+1) g (Nat.succ_pos _) hg).2
    have hTr : truncationValue B (J+1) (1/(g:ℝ)) =
        ∑ j ∈ Finset.range (J+1), PowerSeries.coeff j B/(g:ℝ)^j := by
      simp only [truncationValue,div_eq_mul_inv,one_mul,inv_pow]
    rw [hTr] at h
    calc
      _ ≤ (K (J+1))^(J+1)/(g:ℝ)^(J+1)*W^(J+1)*E := h
      _ = _ := by
        change _ = (1/(g:ℝ)^(J+1))*((p+1:ℕ):ℝ)^(J+1)*
          ((C*(J+1):ℕ):ℝ)^(C*(J+1))*(1+X)^(2*J+2)*E
        rw [show 2*J+2=2*(J+1) by omega]
        dsimp only [K,W]
        simp only [mul_pow,pow_mul]
        ring
  · intro j
    have h := hCoef (j+1) j (Nat.le_succ _)
    have hq : 1≤j+1 := Nat.succ_pos _
    have h₀ : 0≤((j+1+1:ℕ):ℝ)*A (j+1) :=
      mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hA _))
    have hQ : (((j+1+1:ℕ):ℝ)*A (j+1)) ≤ K (j+1) := by
      apply le_trans _ (hScale hq)
      apply le_mul_of_one_le_left h₀
      have hh : (1:ℝ)≤((j+1+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
      linarith
    have hb := h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h₀ hQ _) (by positivity : 0≤W^j)) hE.le)
    calc
      _ ≤ (K (j+1))^j*W^j*E := hb
      _ = _ := by
        dsimp only [K,W]
        simp only [mul_pow,pow_mul]
        ring

/-- The original constant coefficient, including every zero-length slot. -/
theorem source_auxiliary_boundary_coefficient_zero
    {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) (p ell : ℕ)
    (x : Fin ell → ℝ) (hp : 1≤p) (hell : ell≤p) (hx : ∀ i,0≤x i) :
    sourceAuxBoundaryCoefficient G p ell x 0 =
      ∏ i, (if x i=0 then 1 else Real.sinh (x i/2)/(x i/2)) := by
  let k := p-ell+ell
  let L := carrierBoundaryLengths (p-ell) x
  let Φ := ∏ i : Fin k, boundaryFactor 0 (L i)
  have hk : k=p := Nat.sub_add_cancel hell
  have hk₁ : 1≤k := hk.symm ▸ hp
  have hL (i : Fin k) : 0≤L i :=
    Fin.addCases (fun j => by simp only [L,carrierBoundaryLengths,Fin.append_left,le_rfl])
      (fun j => by simpa only [L,carrierBoundaryLengths,Fin.append_right] using hx j) i
  have hLim : Tendsto (sourceAuxBoundaryRatio G p ell x) atTop (𝓝 Φ) := by
    have hT : Tendsto (fun g : ℕ => Φ - ∑' j, boundaryProfileLoss P g k L j) atTop (𝓝 Φ) := by
      simpa only [sub_zero] using
        (show Tendsto (fun _ : ℕ => Φ) atTop (𝓝 Φ) from tendsto_const_nhds).sub
          (boundaryProfileLoss_tsum_tendsto P k hk₁ L)
    apply hT.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g k := by unfold WP.Stable; omega
    have hg₁ : 1≤g := by omega
    have hq := boundaryProfileLoss_tsum_eq P g k hg₁ hk₁ L
    change Φ - (∑' j, boundaryProfileLoss P g k L j) = wpVolume G g k L/cuspVolume G g p
    rw [hq]
    have hCup : cuspVolume G g p = volumeModel P g k :=
      (congrArg (cuspVolume G g) hk.symm).trans (WP.Geometry.cuspVolume_eq_volumeModel P G g k hs)
    rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G g k L hs hL,hCup]
    dsimp only [Φ]
    ring
  have hΦ : Φ = ∏ i, (if x i=0 then 1 else Real.sinh (x i/2)/(x i/2)) := by
    change (∏ i : Fin (p-ell+ell), boundaryFactor 0 (carrierBoundaryLengths (p-ell) x i)) = _
    rw [Fin.prod_univ_add]
    simp only [carrierBoundaryLengths,Fin.append_left,Fin.append_right,boundaryFactor_zero_length,
      Finset.prod_const_one,one_mul]
    exact Finset.prod_congr rfl (fun i _ => (boundary_factor_endpoints (x i)).1)
  rw [sourceAuxBoundaryCoefficient,inverseLimitCoefficient_eq]
  simp only [Fin.sum_univ_zero,sub_zero,pow_zero,one_mul]
  exact hLim.limUnder_eq.trans hΦ

/-- The quotient is the actual nonseparating WP kernel for every admissible
sample scale, with the denominator normalized at the same common genus. -/
def nonseparatingVolumeKernelSeries {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (n : ℕ) (x : ℝ) : PowerSeries ℝ :=
  nonseparatingVolumeNumeratorSeries G n x * (nonseparatingVolumeDenominatorSeries G n)⁻¹

private theorem normalized_nonseparating_volume_quotient {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) : ∃ C : ℕ, 8 ≤ C ∧
      ∀ (n q : ℕ) (x : ℝ), 1 ≤ q → 0 ≤ x →
      let A := ((C * q : ℕ) : ℝ) ^ C * (n + 1 : ℝ)
      let V := (1 + x) ^ 2
      let E := exp x
      let S := nonseparatingVolumeKernelSeries G n x
      (∀ i ≤ q, |PowerSeries.coeff i S| ≤ A ^ i * V ^ i * E) ∧
      ∀ g : ℕ, A ≤ g → |huangNonseparatingKernel G g n x - truncationValue S q (1 / (g : ℝ))| ≤
        A ^ q / (g : ℝ) ^ q * V ^ q * E := by
  obtain ⟨c, hc, hSource⟩ := nonseparating_volume_input_estimates G
  let C₀ := 2051 + 3 * c
  let C := C₀ + 4
  have hC₀ : 8 ≤ C₀ := by dsimp [C₀]; omega
  have hC : 8 ≤ C := by dsimp [C]; omega
  refine ⟨C, hC, ?_⟩
  intro n q x hq hx
  let a := gradedBoundaryScale c n q
  let m := ((q + 1 : ℕ) : ℝ) * a
  let w := (1 + 2 * x) ^ 2
  let V := (1 + x) ^ 2
  let e := exp x
  let A₀ := ((C₀ * q : ℕ) : ℝ) ^ C₀ * (n + 1 : ℝ)
  let A := ((C * q : ℕ) : ℝ) ^ C * (n + 1 : ℝ)
  let D := nonseparatingVolumeDenominatorSeries G n
  let N := nonseparatingVolumeNumeratorSeries G n x
  let S := nonseparatingVolumeKernelSeries G n x
  have hD₀ : PowerSeries.constantCoeff D = 1 := nonseparatingVolumeDenominatorSeries_constant G n
  have hSeries : S * D = N := by
    unfold S nonseparatingVolumeKernelSeries D
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [hD₀, D]), mul_one]
  have ha : 1 ≤ a := by
    have hbase : (1 : ℝ) ≤ ((c * (q + 2) : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos (show 0 < c by omega) (show 0 < q + 2 by omega))
    have hn : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hn)
      (one_le_pow₀ hbase)
  have hm : 1 ≤ m := by
    dsimp [m]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos q) ha
  have hw : 1 ≤ w := one_le_pow₀ (by linarith)
  have hV : 1 ≤ V := one_le_pow₀ (by linarith)
  have hwV : w ≤ 4 * V := by
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + 2 * x)
      (by linarith : 1 + 2 * x ≤ 2 * (1 + x)) 2
    dsimp [w, V]
    nlinarith only [hh]
  obtain ⟨hDen, hNum, hRem⟩ := hSource n q x hq hx
  have hScale : 2 * ((q + 1 : ℕ) : ℝ) * m ≤ A₀ := by
    simpa only [m, a, A₀, C₀, Nat.cast_add, Nat.cast_one] using graded_boundary_scale_to_printed c n q hq
  have hBig : 4 * A₀ ≤ A := by
    have hB₀ : (0 : ℝ) ≤ ((C₀ * q : ℕ) : ℝ) := Nat.cast_nonneg _
    have hB : (4 : ℝ) ≤ ((C * q : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ C * q by nlinarith)
    have hBase : ((C₀ * q : ℕ) : ℝ) ≤ ((C * q : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right q (show C₀ ≤ C by dsimp [C]; omega)
    have hpow := pow_le_pow_left₀ hB₀ hBase C₀
    have hfour : (4 : ℝ) ≤ (((C * q : ℕ) : ℝ) ^ 4) :=
      hB.trans (le_self_pow₀ (by linarith) (by omega))
    have h := mul_le_mul hpow hfour (by norm_num : (0 : ℝ) ≤ 4) (by positivity)
    rw [← pow_add] at h
    dsimp [A, A₀, C] at h ⊢
    nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (n + 1 : ℝ) by positivity)]
  have hLess : m ≤ A₀ := by
    have hqR : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
    have hh := le_mul_of_one_le_left (by linarith : 0 ≤ m) (show 1 ≤ 2 * ((q + 1 : ℕ) : ℝ) by linarith)
    exact hh.trans hScale
  have hProd : m * w ≤ A * V := by
    calc
      _ ≤ A₀ * (4 * V) := mul_le_mul hLess hwV (by linarith) (by linarith)
      _ = (4 * A₀) * V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBig (by linarith)
  have hCoeff : ∀ i ≤ q, |PowerSeries.coeff i S| ≤ m ^ i * w ^ i * e :=
    graded_quotient_coefficients S D N hSeries hD₀ q a w e ha hw (exp_pos _).le
      (by simpa only [a, D, gradedBoundaryScale, mul_assoc, mul_comm, mul_left_comm] using hDen)
      (by simpa only [a, N, w, e, gradedBoundaryScale, mul_assoc, mul_comm, mul_left_comm] using hNum)
  refine ⟨?_, ?_⟩
  · intro i hi
    apply (hCoeff i hi).trans
    rw [← mul_pow, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hProd _) (exp_pos _).le
  · intro g hAg
    have hqR : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos q
    have hA₀ : 0 ≤ A₀ := by positivity
    have hA : A₀ ≤ A := (by linarith : A₀ ≤ 4 * A₀).trans hBig
    have hTwo : 2 * a ≤ A₀ := by
      have ha₀ : 0 ≤ a := by linarith
      have h := mul_le_mul_of_nonneg_right hqR ha₀
      have hm' : a ≤ m := by dsimp [m]; simpa using h
      exact (show 2 * a ≤ 2 * ((q + 1 : ℕ) : ℝ) * m by
        have hh := mul_le_mul hqR hm' ha₀ (by linarith)
        nlinarith only [hh]).trans hScale
    have hgR : 0 < (g : ℝ) := (show 0 < 2 * a by linarith).trans_le (hTwo.trans (hA.trans hAg))
    have hg : 0 < g := by exact_mod_cast hgR
    have hag : a ≤ g := (by linarith : a ≤ 2 * a).trans (hTwo.trans (hA.trans hAg))
    have hdOne := (hRem g 1 hg (by dsimp [a, gradedBoundaryScale] at hag; ring_nf at hag ⊢; exact hag) le_rfl hq).1
    simp only [truncationValue, range_one, sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff,
      pow_zero, mul_one, pow_one] at hdOne
    have hd : (1 / 2 : ℝ) ≤ nonseparatingVolumeDenominator G n g := by
      have hhalf : a / (g : ℝ) ≤ 1 / 2 := (div_le_iff₀ hgR).2 (by linarith [hTwo.trans (hA.trans hAg)])
      have hdOne' : |nonseparatingVolumeDenominator G n g - 1| ≤ a / (g : ℝ) := by
        rw [nonseparatingVolumeDenominatorSeries_constant] at hdOne
        simpa only [a, gradedBoundaryScale, mul_assoc, mul_comm, mul_left_comm] using hdOne
      linarith [(abs_le.mp (hdOne'.trans hhalf)).1]
    have hErr := graded_quotient_remainder S D N hSeries q hq
      (nonseparatingVolumeDenominator G n g) (nonseparatingVolumeNumerator G n x g) a w e g
      hd ha hw (exp_pos _).le hgR (fun i hi => hCoeff i hi.le)
      (fun k hk hkq => by
        have hh := (hRem g k hg (by dsimp [a, gradedBoundaryScale] at hag; ring_nf at hag ⊢; exact hag) hk hkq).1
        simpa only [a, gradedBoundaryScale, mul_assoc, mul_comm, mul_left_comm] using hh)
      (by
        have hh := (hRem g q hg (by dsimp [a, gradedBoundaryScale] at hag; ring_nf at hag ⊢; exact hag) hq le_rfl).2
        simpa only [a, N, w, e, gradedBoundaryScale, mul_assoc, mul_comm, mul_left_comm] using hh)
    rw [nonseparatingVolume_quotient_eq G n g x hg (by linarith)] at hErr
    have hScalar : 2 * ((q + 1 : ℕ) : ℝ) * m ^ q ≤ A₀ ^ q := by
      have hU : 1 ≤ 2 * ((q + 1 : ℕ) : ℝ) := by linarith
      calc
        _ ≤ (2 * ((q + 1 : ℕ) : ℝ)) ^ q * m ^ q := mul_le_mul_of_nonneg_right
          (le_self_pow₀ hU (by omega)) (by positivity)
        _ = (2 * ((q + 1 : ℕ) : ℝ) * m) ^ q := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hScale _
    have hProd' : A₀ * w ≤ A * V := by
      have hh := mul_le_mul_of_nonneg_left hwV hA₀
      nlinarith only [hh, mul_le_mul_of_nonneg_right hBig (show 0 ≤ V by linarith)]
    apply hErr.trans
    calc
      _ ≤ A₀ ^ q / (g : ℝ) ^ q * w ^ q * e := by gcongr
      _ = (A₀ * w) ^ q / (g : ℝ) ^ q * e := by simp only [mul_pow]; ring
      _ ≤ (A * V) ^ q / (g : ℝ) ^ q * e := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hProd' _) (by positivity)) (exp_pos _).le
      _ = _ := by rw [mul_pow]; ring


/-- The exact original local volume statement, including its zero-cusp
case and its full bound at every original truncation order. -/
theorem original_nonseparating_volume_exists_from_shifted {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ u : ℕ → ℕ → ℝ → ℝ, ∃ C : ℕ, 8 ≤ C ∧
      (∀ (n : ℕ) (x : ℝ), 0 ≤ x → u n 0 x = boundaryFactor 0 x ^ 2) ∧
      (∀ (g n R : ℕ) (x : ℝ), 0 ≤ x → ((C * (R + 1) : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ g →
        |huangNonseparatingKernel G g n x - boundaryFactor 0 x ^ 2 -
          ∑ j ∈ Icc 1 R, u n j x / (g : ℝ) ^ j| ≤
          (n + 1 : ℝ) ^ (R + 1) / (g : ℝ) ^ (R + 1) * ((C * (R + 1) : ℕ) : ℝ) ^ (C * (R + 1)) *
            (1 + x) ^ (2 * R + 2) * exp x) ∧
      ∀ (n j : ℕ), 1 ≤ j → ∀ x : ℝ, 0 ≤ x →
        |u n j x| ≤ ((C * (j + 1) * (n + 1) : ℕ) : ℝ) ^ (C * (j + 1)) *
          (1 + x) ^ (C * (j + 1)) * exp x := by
  obtain ⟨C, hC, hQuot⟩ := normalized_nonseparating_volume_quotient G
  let u (n j : ℕ) (x : ℝ) := PowerSeries.coeff j (nonseparatingVolumeKernelSeries G n x)
  have hZero (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : u n 0 x = boundaryFactor 0 x ^ 2 := by
    have hG : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    let a := ((C : ℝ) ^ C) * (n + 1 : ℝ)
    let E := a * (1 + x) ^ 2 * exp x
    have hε : Tendsto (fun g : ℕ => E / (g : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp hG).const_mul E
    have ht : Tendsto (fun g => huangNonseparatingKernel G g n x) atTop (𝓝 (u n 0 x)) := by
      apply real_tendsto_of_abs_error _ _ _ hε
      filter_upwards [hG.eventually (eventually_ge_atTop a)] with g hg
      have hh := (hQuot n 1 x le_rfl hx).2 g (by simpa only [mul_one] using hg)
      simp only [truncationValue, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one] at hh
      refine hh.trans_eq ?_
      dsimp [E, a]
      ring
    exact tendsto_nhds_unique ht (nonseparating_physical_leading_limit G n x hx)
  refine ⟨u, C, hC, hZero, ?_, ?_⟩
  · intro g n R x hx hg
    have hRange : range (R + 1) = insert 0 (Icc 1 R) := by
      ext i
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    have hTrunc : truncationValue (nonseparatingVolumeKernelSeries G n x) (R + 1) (1 / (g : ℝ)) =
        boundaryFactor 0 x ^ 2 + ∑ j ∈ Icc 1 R, u n j x / (g : ℝ) ^ j := by
      simp only [truncationValue, hRange, sum_insert (by simp : 0 ∉ Icc 1 R), pow_zero, mul_one]
      change u n 0 x + _ = _
      rw [hZero n x hx]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [one_div, inv_pow, div_eq_mul_inv]
    have hRaw := (hQuot n (R + 1) x (by omega) hx).2 g hg
    rw [hTrunc] at hRaw
    rw [sub_sub]
    refine hRaw.trans_eq ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (R + 1) = 2 * R + 2 by omega]
    ring
  · intro n j hj x hx
    let q := j + 1
    let b := ((C * q * (n + 1) : ℕ) : ℝ)
    have hb₁ : 1 ≤ b := by dsimp [b]; exact_mod_cast (Nat.mul_pos (Nat.mul_pos (show 0 < C by omega) (show 0 < q by dsimp [q]; omega)) (Nat.succ_pos n))
    have hs₁ : (1 : ℝ) ≤ n + 1 := by have h := Nat.cast_nonneg (α := ℝ) n; linarith
    have hA : ((C * q : ℕ) : ℝ) ^ C * (n + 1 : ℝ) ≤ b ^ C := by
      have hpow := le_self_pow₀ hs₁ (by omega : C ≠ 0)
      have hb : b = ((C * q : ℕ) : ℝ) * (n + 1 : ℝ) := by
        dsimp [b]
        push_cast
        ring
      rw [hb, mul_pow]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hRaw := (hQuot n q x (by dsimp [q]; omega) hx).1 j (by dsimp [q]; omega)
    change |u n j x| ≤ _ at hRaw
    apply hRaw.trans
    have hcost := (pow_le_pow_left₀ (by positivity) hA j).trans
      (show (b ^ C) ^ j ≤ b ^ (C * q) by rw [← pow_mul]; exact pow_le_pow_right₀ hb₁ (Nat.mul_le_mul_left C (show j ≤ q by dsimp [q]; omega)))
    have hlength : ((1 + x) ^ 2) ^ j ≤ (1 + x) ^ (C * q) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul (by omega : 2 ≤ C) (by dsimp [q]; omega))
    exact mul_le_mul_of_nonneg_right (mul_le_mul hcost hlength (by positivity) (by positivity)) (exp_pos _).le

end WP.V5.Spectral.RecordsProof
