import Papers.WP.Proof.HigherOrder.V5AllocatedPathKernelBounds
import Papers.WP.Proof.HigherOrder.V5AllocatedPathJointLoss
import Papers.WP.Proof.HigherOrder.V5AllocatedPathShiftBounds

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma allocated_nonseparating_real_bound (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      let ns := fun j row => (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M j row).toReal
      ∀ j i1 i2 k q : ℕ, 1 ≤ j → i1+i2+k+q = j-1 →
      ∀ a ∈ Ioc (0:ℝ) (σ1-σ0), ∀ d : List ℕ, 1 ≤ d.length →
      ∀ pivot : ℕ, pivot < d.length → ∀ z ∈ kernelReferenceDomain,
      let Z := pathWeight M d.length j a
      ‖allocatedLinearTerm P z d pivot k q (.nonseparating i1 i2)‖ ≤
        C*(2*(d.sum:ℝ)+d.length+1)*Z^k*Real.exp (a/(M:ℝ))*Z^(i1+i2)*
          ((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*Real.exp ((σ0+a*(k:ℝ)/j)*d.sum)*
          ns k .profile*ns i1 .cusp*max (ns i2 .genus) (ns i2 .descent) := by
  obtain ⟨K,Amax,hcontrol⟩ := WP.V5.PolynomialCertificate.kernel_control_on_reference_domain P
  rcases hcontrol with ⟨_ho,_hc,_hsub,_hcover,hρ,hK,_hInf,hAmax,hAb,hw,_hdil,_hsmall⟩
  have hρp : 0 < kernelReferenceRadius := zero_lt_one.trans hρ
  have hgap : Real.exp σ1 < kernelReferenceRadius := (Real.lt_log_iff_exp_lt hρp).mp hσρ
  obtain ⟨Ck,hCk,hkernel⟩ := nonseparating_child_kernel_norm_bound kernelReferenceRadius σ1 K hρp hgap hK
  refine ⟨2*Amax*Ck,by positivity,?_⟩
  intro M hM
  dsimp only
  intro j i1 i2 k q hj horder a ha d hd pivot hpivot z hz
  let p : ℕ := d.length
  let tail := d.eraseIdx pivot
  let t := d[pivot]!
  let Z := pathWeight M p j a
  let E := (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M k .profile).toReal
  let Ci := (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i1 .cusp).toReal
  let Gi := max (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i2 .genus).toReal
    (rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M i2 .descent).toReal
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
  have hi1 : i1 < j := by omega
  have hi2 : i2 < j := by omega
  have hjR : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
  have hap : 0 < a := ha.1
  have hZ : 0 ≤ Z := by dsimp [Z,pathWeight];positivity
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hCi : 0 ≤ Ci := ENNReal.toReal_nonneg
  have hGi : 0 ≤ Gi := le_max_of_le_left ENNReal.toReal_nonneg
  have hτ : 0 ≤ τ := by dsimp [τ];positivity
  have hτ1 : τ ≤ σ1 := by
    have hkjR : (k:ℝ) ≤ j := by exact_mod_cast hk.le
    have he : a*(k:ℝ)/j ≤ a := (div_le_iff₀ hjR).2 (by nlinarith [mul_le_mul_of_nonneg_left hkjR hap.le])
    dsimp [τ]
    linarith [ha.2]
  have hbase : ((p+1:ℕ):ℝ)+(M:ℝ)*j/a = Z+1 := by
    dsimp [Z,pathWeight]
    push_cast
    ring
  have hprof : ∀ v : List ℕ, v.length = tail.length+2 →
      ‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z v k‖ ≤
        ((Z+1)^k*E)*Real.exp (τ*v.sum) := by
    intro v hv
    have hv' : v.length = p+1 := by omega
    have hb := profile_bound_by_rescaled_path_sup P σ0 σ1 hσ0 hσ01 hσρ M j k hM hk a ha
      v (by omega) z hz
    rw [hv',hbase] at hb
    exact hb.trans_eq (by dsimp [E,τ];ring)
  have hchild := hkernel P z (hw z hz) τ hτ hτ1 k ((Z+1)^k*E) (by positivity) tail t hprof
  rw [hsum] at hchild
  have hsc : tail.length+2 = p+1 := by omega
  have hcusp := cusp_bound_by_rescaled_path_sup P σ0 σ1 hσ0 hσ01 hσρ M (p+1) j i1 hM
    (by omega) hi1 a ha z hz
  rw [hbase] at hcusp
  have hgenus := genus_bound_by_rescaled_path_sup P σ0 σ1 hσ0 hσ01 hσρ M p j i2 hM hd hi2 a ha z hz
  have hshift := allocated_linear_shift_weight_bound (.nonseparating i1 i2) j k q M p hj
    (by simpa only [scalarOrder] using horder) hM a hap
  have hcost : ((d.sum:ℝ)+1) ≤ 2*(d.sum:ℝ)+(p:ℝ)+1 := by
    linarith [Nat.cast_nonneg (α := ℝ) d.sum,Nat.cast_nonneg (α := ℝ) p]
  have halloc : ‖allocatedLinearTerm P z d pivot k q (.nonseparating i1 i2)‖ ≤
      2*Amax*((Z+1)^i1*Ci)*(Z^i2*Gi)*((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*
        (Ck*((d.sum:ℝ)+1)*((Z+1)^k*E)*Real.exp (τ*d.sum)) := by
    dsimp only [allocatedLinearTerm]
    change ‖2*ComplexCanonical.kernelA kernelReferenceRoot z*
      ComplexCanonical.cuspCoefficient P kernelReferenceRoot z (tail.length+2) i1*
      ComplexCanonical.genusCoefficient P kernelReferenceRoot z (tail.length+1) i2*
      linearShiftCoefficient (.nonseparating i1 i2) k q*nonseparatingChildSum P z tail t k‖ ≤ _
    rw [hsc,htail]
    repeat rw [norm_mul]
    norm_num only [Complex.norm_ofNat]
    gcongr
    · exact hAb z hz
    · exact hgenus
  have hloss := allocated_nonseparating_joint_scale_loss M p j i1 i2 k a hM hap hj (by omega)
  have hrest : 0 ≤ 2*Amax*Ck*((d.sum:ℝ)+1)*((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*
      Real.exp (τ*d.sum)*E*Ci*Gi := by positivity
  calc
    _ ≤ 2*Amax*((Z+1)^i1*Ci)*(Z^i2*Gi)*((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*
        (Ck*((d.sum:ℝ)+1)*((Z+1)^k*E)*Real.exp (τ*d.sum)) := halloc
    _ = (2*Amax*Ck*((d.sum:ℝ)+1)*((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*
      Real.exp (τ*d.sum)*E*Ci*Gi)*((Z+1)^i1*Z^i2*(Z+1)^k) := by ring
    _ ≤ (2*Amax*Ck*((d.sum:ℝ)+1)*((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*
      Real.exp (τ*d.sum)*E*Ci*Gi)*(Z^(i1+i2+k)*Real.exp (a/(M:ℝ))) :=
      mul_le_mul_of_nonneg_left hloss hrest
    _ ≤ (2*Amax*Ck*(2*(d.sum:ℝ)+(p:ℝ)+1)*((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*
      Real.exp (τ*d.sum)*E*Ci*Gi)*(Z^(i1+i2+k)*Real.exp (a/(M:ℝ))) := by gcongr
    _ = _ := by
      change _ = 2*Amax*Ck*(2*(d.sum:ℝ)+(p:ℝ)+1)*Z^k*Real.exp (a/(M:ℝ))*Z^(i1+i2)*
        ((a/(M:ℝ))^q*Z^q/(q.factorial:ℝ))*Real.exp (τ*d.sum)*E*Ci*Gi
      rw [pow_add]
      ring

end WP.HigherOrder.V5
