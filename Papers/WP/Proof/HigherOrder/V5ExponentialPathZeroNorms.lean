import Papers.WP.Proof.HigherOrder.V5ExponentialPathSupFinite

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma raw_path_sup_zero (P : PsiTheory) (σ0 σ1 : ℝ) (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1)
    (M : ℕ) (row : FourRow) :
    rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M 0 row = 1 := by
  have hzero : (0:ℂ) ∈ kernelReferenceDomain := by
    obtain ⟨K,Amax,hkernel⟩ := WP.V5.PolynomialCertificate.kernel_control_on_reference_domain P
    simpa only [Complex.ofReal_zero] using hkernel.2.2.2.1 0 ⟨le_rfl,y₀_pos.le⟩
  let a : ℝ := (σ1-σ0)/2
  have ha : a ∈ Ioc (0:ℝ) (σ1-σ0) := ⟨half_pos (sub_pos.mpr hσ01),half_le_self (sub_pos.mpr hσ01).le⟩
  cases row with
  | profile =>
    apply le_antisymm
    · simp only [rawPathCoefficientSup]
      refine iSup_le (fun b => iSup_le (fun hb => iSup_le (fun d => iSup_le (fun _hd =>
        iSup_le (fun z => iSup_le (fun _hz => ?_))))))
      simp only [ComplexCanonical.profileCoefficient_zero,norm_one,pow_zero,one_mul]
      have he : 1 ≤ Real.exp ((σ0+b)*d.sum) := Real.one_le_exp (by
        exact mul_nonneg (by linarith [hb.1]) (Nat.cast_nonneg _))
      have hpos : 0 < Real.exp ((σ0+b)*d.sum) := Real.exp_pos _
      have hdiv : 1/Real.exp ((σ0+b)*d.sum) ≤ 1 := (div_le_one hpos).2 he
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hdiv
    · have hp : ENNReal.ofReal
          (‖ComplexCanonical.profileCoefficient P kernelReferenceRoot (0:ℂ) [0] 0‖ /
            (pathWeight M ([0]:List ℕ).length 0 a^0*Real.exp ((σ0+a)*((([0]:List ℕ).sum:ℕ):ℝ)))) ≤
          rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M 0 .profile :=
        le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le [0] (le_iSup_of_le (by simp) (
          le_iSup_of_le (0:ℂ) (le_iSup_of_le hzero le_rfl)))))
      simpa only [ComplexCanonical.profileCoefficient_zero,norm_one,List.sum_cons,List.sum_nil,
        zero_add,Nat.cast_zero,mul_zero,Real.exp_zero,pow_zero,mul_one,div_one,ENNReal.ofReal_one] using hp
  | cusp =>
    apply le_antisymm
    · simp only [rawPathCoefficientSup,ComplexCanonical.cuspCoefficient_zero,norm_one,pow_zero,
        div_one,ENNReal.ofReal_one]
      exact iSup_le (fun _ => iSup_le (fun _ => iSup_le (fun _ => iSup_le (fun _ =>
        iSup_le (fun _ => iSup_le (fun _ => le_rfl))))))
    · have hp : ENNReal.ofReal
          (‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot (0:ℂ) 1 0‖/pathWeight M 1 0 a^0) ≤
          rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M 0 .cusp :=
        le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le 1 (le_iSup_of_le le_rfl (
          le_iSup_of_le (0:ℂ) (le_iSup_of_le hzero le_rfl)))))
      simpa only [ComplexCanonical.cuspCoefficient_zero,norm_one,pow_zero,div_one,ENNReal.ofReal_one] using hp
  | genus =>
    apply le_antisymm
    · simp only [rawPathCoefficientSup,ComplexCanonical.genusCoefficient_zero,norm_one,pow_zero,
        div_one,ENNReal.ofReal_one]
      exact iSup_le (fun _ => iSup_le (fun _ => iSup_le (fun _ => iSup_le (fun _ =>
        iSup_le (fun _ => iSup_le (fun _ => le_rfl))))))
    · have hp : ENNReal.ofReal
          (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot (0:ℂ) 2 0‖/pathWeight M 2 0 a^0) ≤
          rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M 0 .genus :=
        le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le 2 (le_iSup_of_le le_rfl (
          le_iSup_of_le (0:ℂ) (le_iSup_of_le hzero le_rfl)))))
      simpa only [ComplexCanonical.genusCoefficient_zero,norm_one,pow_zero,div_one,ENNReal.ofReal_one] using hp
  | descent =>
    apply le_antisymm
    · simp only [rawPathCoefficientSup,ComplexCanonical.genusCoefficient_zero,norm_one,pow_zero,
        div_one,ENNReal.ofReal_one]
      exact iSup_le (fun _ => iSup_le (fun _ => iSup_le (fun _ => iSup_le (fun _ => le_rfl))))
    · have hp : ENNReal.ofReal
          (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot (0:ℂ) 1 0‖/pathWeight M 1 0 a^0) ≤
          rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M 0 .descent :=
        le_iSup_of_le a (le_iSup_of_le ha (le_iSup_of_le (0:ℂ) (le_iSup_of_le hzero le_rfl)))
      simpa only [ComplexCanonical.genusCoefficient_zero,norm_one,pow_zero,div_one,ENNReal.ofReal_one] using hp

end WP.HigherOrder.V5
