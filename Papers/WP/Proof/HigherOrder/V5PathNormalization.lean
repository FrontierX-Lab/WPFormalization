import Papers.WP.Proof.HigherOrder.V5PathDegreeGapAndShifts
import Papers.WP.Proof.HigherOrder.V5AllocatedLinearPathBound

noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

lemma allocated_path_normalization_real (M p j k q : ℕ) (hM : 2 ≤ M)
    (hp : 1 ≤ p) (hkj : k < j) (σ0 a D C : ℝ) (ha : 0 < a) (hD : 0 ≤ D) (hC : 0 ≤ C) :
    (C*(D+p+1)*Real.exp ((σ0+a*(k:ℝ)/j)*D)*Real.exp (a/(M:ℝ))*
      (a/(M:ℝ))^q/(q.factorial:ℝ)*pathWeight M p j a^(j-1)) /
        (pathWeight M p j a^j*Real.exp ((σ0+a)*D)) ≤
    3*C*Real.exp (a/(M:ℝ))*((a/(M:ℝ))^q/(q.factorial:ℝ)) := by
  have hj : 1 ≤ j := by omega
  have hj0 : (j:ℝ) ≠ 0 := by positivity
  have hZ : 0 < pathWeight M p j a := by unfold pathWeight;positivity
  have hpow : pathWeight M p j a^j = pathWeight M p j a^(j-1)*pathWeight M p j a := by
    rw [←pow_succ]
    congr 1
    omega
  have hexp : Real.exp ((σ0+a*(k:ℝ)/j)*D)/Real.exp ((σ0+a)*D) =
      Real.exp (-a*((j-k:ℕ):ℝ)*D/j) := by
    rw [←Real.exp_sub,Nat.cast_sub (Nat.le_of_lt hkj)]
    congr 1
    field_simp
    ring
  have hcancel :
      (C*(D+p+1)*Real.exp ((σ0+a*(k:ℝ)/j)*D)*Real.exp (a/(M:ℝ))*
        (a/(M:ℝ))^q/(q.factorial:ℝ)*pathWeight M p j a^(j-1)) /
          (pathWeight M p j a^j*Real.exp ((σ0+a)*D)) =
      (C*Real.exp (a/(M:ℝ))*((a/(M:ℝ))^q/(q.factorial:ℝ)))*
        (((D+p+1)*Real.exp (-a*((j-k:ℕ):ℝ)*D/j))/pathWeight M p j a) := by
    rw [←hexp,hpow]
    field_simp
  rw [hcancel]
  have hgap := (source_path_degree_gap M p j k hM hp hkj a D ha hD)
  have hratio : ((D+p+1)*Real.exp (-a*((j-k:ℕ):ℝ)*D/j))/pathWeight M p j a ≤ 3 :=
    (div_le_iff₀ hZ).mpr (by simpa [mul_comm] using hgap.1.trans hgap.2)
  have hpos : 0 ≤ C*Real.exp (a/(M:ℝ))*((a/(M:ℝ))^q/(q.factorial:ℝ)) := by positivity
  exact (mul_le_mul_of_nonneg_left hratio hpos).trans_eq (by ring)

lemma normalized_allocated_path_bound (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      let ns := rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M
      ∀ j k q : ℕ, ∀ role : LinearAllocation, 1 ≤ j → scalarOrder role+k+q = j-1 →
      ∀ a ∈ Ioc (0:ℝ) (σ1-σ0), ∀ d : List ℕ, 1 ≤ d.length →
      ∀ v dir n, IsDegreePath v dir n d → ∀ z ∈ kernelReferenceDomain,
      ENNReal.ofReal (allocatedPathNorm P z v dir n k q role /
        (pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum))) ≤
        ENNReal.ofReal (C*Real.exp (a/(M:ℝ)))*ns k .profile*scalarSupProduct ns role*
          ENNReal.ofReal ((a/(M:ℝ))^q/(q.factorial:ℝ)) := by
  obtain ⟨C,hC,hpath⟩ := allocated_linear_ennreal_path P σ0 σ1 hσ0 hσ01 hσρ
  refine ⟨3*C,by positivity,?_⟩
  intro M hM
  dsimp only
  intro j k q role hj horder a ha d hd v dir n hv z hz
  have hk : k < j := by omega
  have hap : 0 < a := ha.1
  have hZ : 0 < pathWeight M d.length j a := by unfold pathWeight;positivity
  let den := pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum)
  have hden : 0 < den := by dsimp [den];positivity
  let A := C*((d.sum:ℝ)+d.length+1)*Real.exp ((σ0+a*(k:ℝ)/j)*d.sum)*
    Real.exp (a/(M:ℝ))*(a/(M:ℝ))^q/(q.factorial:ℝ)*pathWeight M d.length j a^(j-1)
  let ns := rawPathCoefficientSup P kernelReferenceDomain σ0 σ1 M
  have hb := hpath M hM j k q role hj horder a ha d hd v dir n hv z hz
  change ENNReal.ofReal (allocatedPathNorm P z v dir n k q role) ≤
    ENNReal.ofReal A*ns k .profile*scalarSupProduct ns role at hb
  have hnormal := allocated_path_normalization_real M d.length j k q hM hd hk σ0 a d.sum C
    ha.1 (Nat.cast_nonneg _) hC.le
  change A/den ≤ (3*C)*Real.exp (a/(M:ℝ))*((a/(M:ℝ))^q/(q.factorial:ℝ)) at hnormal
  calc
    _ = ENNReal.ofReal den⁻¹*ENNReal.ofReal (allocatedPathNorm P z v dir n k q role) := by
      rw [←ENNReal.ofReal_mul (by positivity : 0 ≤ den⁻¹)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal den⁻¹*(ENNReal.ofReal A*ns k .profile*scalarSupProduct ns role) := by gcongr
    _ = ENNReal.ofReal (A/den)*ns k .profile*scalarSupProduct ns role := by
      rw [div_eq_mul_inv,ENNReal.ofReal_mul' (by positivity : 0 ≤ den⁻¹)]
      ac_rfl
    _ ≤ ENNReal.ofReal ((3*C)*Real.exp (a/(M:ℝ))*((a/(M:ℝ))^q/(q.factorial:ℝ)))*
        ns k .profile*scalarSupProduct ns role := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (3*C)*Real.exp (a/(M:ℝ)))]
      dsimp [ns]
      ac_rfl

end WP.HigherOrder.V5
