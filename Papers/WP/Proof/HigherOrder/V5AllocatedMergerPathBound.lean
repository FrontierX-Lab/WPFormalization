import Papers.WP.Proof.HigherOrder.V5AllocatedNonseparatingPathBound

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma allocated_merger_real_bound (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      let ns := fun j row => (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j row).toReal
      ∀ j i k q : ℕ, 1 ≤ j → i+k+q = j-1 →
      ∀ a ∈ Ioc (0:ℝ) (σ1-σ0), ∀ d : List ℕ, 1 ≤ d.length →
      ∀ pivot : ℕ, pivot < d.length → ∀ z ∈ kernelReferenceDomain,
      let Z := pathWeight M d.length j a
      ‖allocatedLinearTerm P z d pivot k q (.merger i)‖ ≤
        C*(2*(d.sum:ℝ)+d.length+1)*Z^k*Real.exp (a/(M:ℝ))*Z^i*
          ((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*Real.exp ((σ0+a*(k:ℝ)/j)*d.sum)*
          ns k .profile*ns i .cusp := by
  obtain ⟨K,Amax,hcontrol⟩ := WP.V5.PolynomialCertificate.kernel_control_on_reference_domain P
  rcases hcontrol with ⟨_ho,_hc,_hsub,_hcover,hρ,hK,_hInf,hAmax,hAb,hw,_hdil,_hsmall⟩
  have hρp : 0 < kernelReferenceRadius := zero_lt_one.trans hρ
  have hgap : Real.exp σ1 < kernelReferenceRadius := (Real.lt_log_iff_exp_lt hρp).mp hσρ
  obtain ⟨Ck,hCk,hkernel⟩ := merger_child_kernel_norm_bound kernelReferenceRadius σ1 K hρp hgap hK
  refine ⟨Amax*Ck,by positivity,?_⟩
  intro M hM
  dsimp only
  intro j i k q hj horder a ha d hd pivot hpivot z hz
  let p : ℕ := d.length
  let tail := d.eraseIdx pivot
  let t := d[pivot]!
  let Z := pathWeight M p j a
  let E := (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M k .profile).toReal
  let Ci := (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i .cusp).toReal
  let τ := σ0+a*(k:ℝ)/j
  have htail : tail.length+1 = p := by
    dsimp [tail,p]
    rw [List.length_eraseIdx_of_lt hpivot]
    omega
  have hsum : (t::tail).sum = d.sum := by
    obtain ⟨he,_⟩ := sum_eraseIdx_component d pivot hpivot
    dsimp [t,tail]
    omega
  have hk : k < j := by omega
  have hi : i < j := by omega
  have hjR : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
  have hap : 0 < a := ha.1
  have hZ : 0 ≤ Z := by dsimp [Z,pathWeight];positivity
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hCi : 0 ≤ Ci := ENNReal.toReal_nonneg
  have hτ : 0 ≤ τ := by dsimp [τ];positivity
  have hτ1 : τ ≤ σ1 := by
    have hkjR : (k:ℝ) ≤ j := by exact_mod_cast hk.le
    have he : a*(k:ℝ)/j ≤ a := (div_le_iff₀ hjR).2 (by nlinarith [mul_le_mul_of_nonneg_left hkjR hap.le])
    dsimp [τ]
    linarith [ha.2]
  by_cases htn : 1 ≤ tail.length
  · have hbase : ((tail.length:ℝ)+(M:ℝ)*j/a) ≤ Z := by
      dsimp [Z,pathWeight]
      have he : (tail.length:ℝ) ≤ p := by exact_mod_cast (show tail.length ≤ p by omega)
      linarith
    have hprof : ∀ v : List ℕ, v.length = tail.length →
        ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z v k‖ ≤
          (Z^k*E)*Real.exp (τ*v.sum) := by
      intro v hv
      have hb := profile_bound_by_rescaled_path_sup P σ0 σ1 hσ0 hσ01 hσρ M j k hM hk a ha
        v (by omega) z hz
      rw [hv] at hb
      calc
        _ ≤ (((tail.length:ℝ)+(M:ℝ)*j/a)^k)*Real.exp (τ*v.sum)*E := hb
        _ ≤ Z^k*Real.exp (τ*v.sum)*E := by gcongr
        _ = _ := by ring
    have hcusp := cusp_bound_by_rescaled_path_sup P σ0 σ1 hσ0 hσ01 hσρ M tail.length j i hM
      htn hi a ha z hz
    have hcusp' : ‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z tail.length i‖ ≤ Z^i*Ci := by
      apply hcusp.trans
      gcongr
    have hlabels : (∑ other ∈ Finset.range tail.length, (2*(tail[other]!:ℝ)+1)) ≤
        2*(d.sum:ℝ)+(p:ℝ)+1 := by
      have hs := sum_range_getElem tail (fun k : ℕ => (k:ℝ))
      have hc : (tail.map (fun k : ℕ => (k:ℝ))).sum = (tail.sum:ℝ) :=
        (map_list_sum (Nat.castAddMonoidHom ℝ) tail).symm
      rw [hc] at hs
      rw [Finset.sum_add_distrib,←Finset.mul_sum,hs]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      have hD : (tail.sum:ℝ) ≤ d.sum := by
        have he : tail.sum ≤ d.sum := by rw [←hsum,List.sum_cons];omega
        exact_mod_cast he
      have hlen : (tail.length:ℝ) ≤ p := by exact_mod_cast (show tail.length ≤ p by omega)
      linarith
    have hks : ‖∑ other ∈ Finset.range tail.length, (2*(tail[other]!:ℂ)+1)*mergerChildSum P z tail t k other‖ ≤
        (2*(d.sum:ℝ)+(p:ℝ)+1)*(Ck*(Z^k*E)*Real.exp (τ*d.sum)) := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ other ∈ Finset.range tail.length, (2*(tail[other]!:ℝ)+1)*(Ck*(Z^k*E)*Real.exp (τ*d.sum)) := by
          apply Finset.sum_le_sum
          intro other ho
          have hb := hkernel P z (hw z hz) τ hτ hτ1 k (Z^k*E) (by positivity)
            tail t other (Finset.mem_range.mp ho) hprof
          rw [hsum] at hb
          have hf : (2*(tail[other]!:ℂ)+1) = ((2*tail[other]!+1:ℕ):ℂ) := by push_cast;rfl
          rw [norm_mul,hf,Complex.norm_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
          exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (∑ other ∈ Finset.range tail.length, (2*(tail[other]!:ℝ)+1))*(Ck*(Z^k*E)*Real.exp (τ*d.sum)) := by
          rw [←Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hlabels (by positivity)
    have hshift := allocated_linear_shift_weight_bound (.merger i) j k q M p hj
      (by simpa only [scalarOrder] using horder) hM a hap
    have halloc : ‖allocatedLinearTerm P z d pivot k q (.merger i)‖ ≤
        Amax*(Z^i*Ci)*((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*
          ((2*(d.sum:ℝ)+(p:ℝ)+1)*(Ck*(Z^k*E)*Real.exp (τ*d.sum))) := by
      dsimp only [allocatedLinearTerm]
      repeat rw [norm_mul]
      gcongr
      exact hAb z hz
    have he : 1 ≤ Real.exp (a/(M:ℝ)) := Real.one_le_exp (by positivity)
    calc
      _ ≤ Amax*(Z^i*Ci)*((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*
          ((2*(d.sum:ℝ)+(p:ℝ)+1)*(Ck*(Z^k*E)*Real.exp (τ*d.sum))) := halloc
      _ = Amax*Ck*(2*(d.sum:ℝ)+(p:ℝ)+1)*Z^k*1*Z^i*
          ((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*Real.exp (τ*d.sum)*E*Ci := by ring
      _ ≤ _ := by gcongr
  · have ht0 : tail.length = 0 := by omega
    have hzterm : allocatedLinearTerm P z d pivot k q (.merger i) = 0 := by
      dsimp only [allocatedLinearTerm]
      change ComplexCanonical.kernelA kernelReferenceRoot z*
        ComplexCanonical.cuspCoefficient P kernelReferenceRoot z tail.length i*
        linearShiftCoefficient (.merger i) k q*
        (∑ other ∈ Finset.range tail.length, (2*(tail[other]!:ℂ)+1)*mergerChildSum P z tail t k other) = 0
      simp only [ht0,Finset.range_zero,Finset.sum_empty,mul_zero]
    rw [hzterm,norm_zero]
    positivity

end WP.HigherOrder.V5
