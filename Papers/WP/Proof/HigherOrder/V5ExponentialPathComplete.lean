import Papers.WP.Proof.HigherOrder.V5FullLinearPathBudget
import Papers.WP.Proof.HigherOrder.V5ActualLinearCoefficientIdentity
import Papers.WP.Proof.HigherOrder.V5PathSeparatingCounts

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

theorem exponential_degree_path_sum_proved (P : PsiTheory) (σ0 σ1 : ℝ)
    (hσ0 : 0 < σ0) (hσ01 : σ0 < σ1) (hσρ : σ1 < Real.log kernelReferenceRadius) :
    ∃ (Ω : Set ℂ) (C0 Amax C C1 : ℝ),
      PolynomialKernelControl P Ω kernelReferenceRadius C0 Amax ∧
      1 ≤ C ∧ C0 ≤ C ∧ C1 = 3*C ∧
      ∀ M : ℕ, 2 ≤ M → 2*(σ1-σ0) ≤ (M : ℝ) →
      let norms := rawPathCoefficientSup P Ω σ0 σ1 M
      (∀ row, norms 0 row = 1) ∧
      (∀ d : List ℕ, ∀ z ∈ Ω,
        ComplexCanonical.profileCoefficient P kernelReferenceRoot z d 0 = 1) ∧
      (∀ tail : List ℕ, ∀ t k other : ℕ, other < tail.length → ∀ z ∈ Ω,
        Summable (fun l => ‖mergerChildSummand P z tail t k other l‖)) ∧
      (∀ tail : List ℕ, ∀ t k : ℕ, ∀ z ∈ Ω,
        Summable (fun l => ‖nonseparatingChildSummand P z tail t k l‖)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ a ∈ Ioc (0 : ℝ) (σ1-σ0),
        ∀ k q : ℕ, ∀ role : LinearAllocation, scalarOrder role+k+q = j-1 →
        let i := scalarOrder role
        let aprime := a*(k : ℝ)/j
        (k = 0 → aprime = 0) ∧
        (0 < k → aprime ∈ Ioc (0 : ℝ) (σ1-σ0) ∧
          (M : ℝ)*k/aprime = (M : ℝ)*j/a) ∧
        (∀ d : List ℕ, 1 ≤ d.length → ∀ pivot : ℕ, pivot < d.length → ∀ z ∈ Ω,
          ENNReal.ofReal ‖allocatedLinearTerm P z d pivot k q role‖ ≤
            ENNReal.ofReal (C*(2*(d.sum : ℝ)+d.length+1)*
              pathWeight M d.length j a^k*Real.exp (a/(M : ℝ))*
              pathWeight M d.length j a^i*
              ((a/(M : ℝ))^q*pathWeight M d.length j a^q/(q.factorial : ℝ))*
              Real.exp ((σ0+aprime)*d.sum))*norms k .profile*scalarSupProduct norms role) ∧
        (∀ d : List ℕ, 1 ≤ d.length → ∀ v dir n, IsDegreePath v dir n d → ∀ z ∈ Ω,
          n = d.sum ∧ (∀ s < n, (v s).sum = s) ∧
          ENNReal.ofReal (allocatedPathNorm P z v dir n k q role) ≤
            ENNReal.ofReal (C*((d.sum : ℝ)+d.length+1)*Real.exp ((σ0+aprime)*d.sum)*
              Real.exp (a/(M : ℝ))*(a/(M : ℝ))^q/(q.factorial : ℝ)*
                pathWeight M d.length j a^(j-1))*norms k .profile*scalarSupProduct norms role) ∧
        (∀ p : ℕ, 1 ≤ p → ∀ D : ℝ, 0 ≤ D →
          (D+p+1)*Real.exp (-a*((j-k : ℕ) : ℝ)*D/j) ≤
            p+1+(j : ℝ)/(Real.exp 1*a*((j-k : ℕ) : ℝ)) ∧
          p+1+(j : ℝ)/(Real.exp 1*a*((j-k : ℕ) : ℝ)) ≤ 3*pathWeight M p j a)) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ d : List ℕ, 1 ≤ d.length → ∀ pivot : ℕ,
        pivot < d.length → ∀ z ∈ Ω,
        fullLinearCoefficient P z d pivot j = PowerSeries.coeff j
          (ComplexCanonical.mergerSeries kernelReferenceRoot z (completeComplexJet P z)
            d[pivot]! (d.eraseIdx pivot)+
           ComplexCanonical.nonseparatingSeries kernelReferenceRoot z (completeComplexJet P z)
            d[pivot]! (d.eraseIdx pivot))) ∧
      (∀ j : ℕ, 1 ≤ j → ∀ a ∈ Ioc (0 : ℝ) (σ1-σ0),
        ∀ d : List ℕ, 1 ≤ d.length → ∀ v dir n, IsDegreePath v dir n d → ∀ z ∈ Ω,
        ENNReal.ofReal (fullLinearPathNorm P z v dir n j/
          (pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum))) ≤
            ENNReal.ofReal (C*Real.exp (a/(M : ℝ)))*fullLinearBudget norms M j a) ∧
      (∀ j p g s r : ℕ, 1 ≤ p → r = 2*g+s → 2 ≤ r → r ≤ j →
        Stable g (s+1) → ∀ a ∈ Ioc (0 : ℝ) (σ1-σ0),
        complexity g (s+1) = r-1 ∧
        (dimension g (s+1) : ℝ) = (g : ℝ)+r-2 ∧
        (dimension g (s+1) : ℝ) ≤ 3*(r : ℝ)/2-2 ∧
        (∀ tail : List ℕ, tail.length = s →
          (boundedNodeDegrees g tail).card ≤ 2*r+1 ∧
          (∀ node : ℕ, dimension g (s+1) < node+tail.sum → ∀ z ∈ Ω,
            WP.Analysis.complexSmallW P kernelReferenceRoot g (node::tail) z = 0) ∧
          (∀ node : ℕ, ∀ z ∈ Ω,
            ‖WP.Analysis.complexSmallW P kernelReferenceRoot g (node::tail) z‖ ≤
              C^r*Real.Gamma ((r-1 : ℕ) : ℝ))) ∧
        C^r*(Nat.choose (p-1) s : ℝ)*(2*(r : ℝ)+1)*Real.Gamma ((r-1 : ℕ) : ℝ) ≤
          C1^r*((p+r : ℕ) : ℝ)^r ∧
        C1^r*((p+r : ℕ) : ℝ)^r ≤ C1^r*pathWeight M p j a^r ∧
        (∀ D : ℕ, (∑ m ∈ Finset.range D, Real.exp ((σ0+a)*m)) ≤
          C*Real.exp ((σ0+a)*D)) ∧
        (∀ q : ℕ, (((j*r : ℕ) : ℝ)^q/(q.factorial : ℝ)) ≤
          (a/(M : ℝ))^q*pathWeight M p j a^q*Real.exp (r : ℝ)) ∧
        (∀ factors : List (ℝ × ℕ), ∀ i k q : ℕ, r+i+k+q = j →
          shiftExponent factors ≤ r+i+k →
          (∀ ca ∈ factors, |ca.1| ≤ (r : ℝ)) →
          |PowerSeries.coeff q (rationalShiftProduct factors)| ≤
            (((j*r : ℕ) : ℝ)^q/(q.factorial : ℝ))) ∧
        (∀ v pchild : ℕ, pchild ≤ p+r → r+v ≤ j →
          pathWeight M pchild v a^v ≤ pathWeight M p j a^v)) := by
  obtain ⟨C0,Amax,hcontrol⟩ := WP.V5.PolynomialCertificate.kernel_control_on_reference_domain P
  obtain ⟨Cp,hCp,hpoint⟩ := allocated_linear_ennreal_pointwise P σ0 σ1 hσ0 hσ01 hσρ
  obtain ⟨Ca,hCa,hpath⟩ := allocated_linear_ennreal_path P σ0 σ1 hσ0 hσ01 hσρ
  obtain ⟨Cf,hCf,hfull⟩ := normalized_full_linear_path_bound P σ0 σ1 hσ0 hσ01 hσρ
  have hden : 0 < Real.exp σ0-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ0)
  have hrec : 0 < 1/(Real.exp σ0-1) := by positivity
  let C := 1+|C0|+Cp+Ca+Cf+1/(Real.exp σ0-1)
  have hC1 : 1 ≤ C := by dsimp [C];linarith [abs_nonneg C0]
  have hC0 : C0 ≤ C := by dsimp [C];linarith [le_abs_self C0]
  have hCpC : Cp ≤ C := by dsimp [C];linarith [abs_nonneg C0]
  have hCaC : Ca ≤ C := by dsimp [C];linarith [abs_nonneg C0]
  have hCfC : Cf ≤ C := by dsimp [C];linarith [abs_nonneg C0]
  have hrecC : 1/(Real.exp σ0-1) ≤ C := by dsimp [C];linarith [abs_nonneg C0]
  have hσ0ρ : σ0 < Real.log kernelReferenceRadius := hσ01.trans hσρ
  have hchildren := actual_path_child_norm_summable P σ0 hσ0 hσ0ρ
  refine ⟨kernelReferenceDomain,C0,Amax,C,3*C,hcontrol,hC1,hC0,rfl,?_⟩
  intro M hM hgapM
  dsimp only
  refine ⟨?_,?_,hchildren.1,hchildren.2,?_,?_,?_,?_⟩
  · exact raw_path_sup_zero P σ0 σ1 hσ0 hσ01 M
  · intro d z hz
    exact ComplexCanonical.profileCoefficient_zero P kernelReferenceRoot z d
  · intro j hj a ha k q role horder
    have hk : k < j := by omega
    have hap : 0 < a := ha.1
    have hZ : ∀ p, 0 ≤ pathWeight M p j a := by intro p;unfold pathWeight;positivity
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro hk0
      simp [hk0]
    · intro hkpos
      refine ⟨path_child_admissible_parameter _ _ j k (sub_pos.mpr hσ01) ha hkpos hk,?_⟩
      have hk0 : (k:ℝ) ≠ 0 := by positivity
      have hj0 : (j:ℝ) ≠ 0 := by positivity
      field_simp
    · intro d hd pivot hpivot z hz
      have hZd := hZ d.length
      have hb := hpoint M hM j k q role hj horder a ha d hd pivot hpivot z hz
      apply hb.trans
      gcongr
    · intro d hd v dir n hv z hz
      obtain ⟨hstep,hn⟩ := degree_path_sum_eq_step v dir n d hv
      refine ⟨hn,fun s hs => hstep s (by omega),?_⟩
      have hb := hpath M hM j k q role hj horder a ha d hd v dir n hv z hz
      apply hb.trans
      gcongr
      exact pow_nonneg (hZ d.length) _
    · intro p hp D hD
      exact source_path_degree_gap M p j k hM hp hk a D ha.1 hD
  · intro j hj d hd pivot hpivot z hz
    exact actual_full_linear_coefficient_identity P σ0 hσ0 hσ0ρ j hj d pivot z hz
  · intro j hj a ha d hd v dir n hv z hz
    have hb := hfull M hM j hj a ha d hd v dir n hv z hz
    apply hb.trans
    gcongr
  · intro j p g s r hp hr hr2 hrj hs a ha
    have hap : 0 < a := ha.1
    have haM : a ≤ (M:ℝ) := by linarith [ha.2,sub_pos.mpr hσ01]
    have hC : 0 ≤ C := zero_le_one.trans hC1
    have hZ : 0 ≤ pathWeight M p j a := by unfold pathWeight;positivity
    have hgeo := bounded_component_dimension_geometry g s r hr hr2
    refine ⟨hgeo.1,hgeo.2.1,hgeo.2.2,?_,?_,?_,?_,?_,?_,?_⟩
    · intro tail htail
      refine ⟨bounded_node_degrees_count g s r hr tail htail,?_,?_⟩
      · intro node hnode z hz
        apply bounded_node_excess_zero P g tail node _ z
        simpa only [htail] using hnode
      · intro node z hz
        exact bounded_component_gamma_path_bound P _ _ C0 Amax C hcontrol hC1 hC0 g s r hr hr2 hs tail htail node z hz
    · exact path_small_component_label_count C hC p r s hr2 (by omega)
    · have hweight : ((p+r:ℕ):ℝ) ≤ pathWeight M p j a := by
        unfold pathWeight
        push_cast
        have hrR : (r:ℝ) ≤ j := by exact_mod_cast hrj
        have hMj : (j:ℝ)*a ≤ (M:ℝ)*j := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hjdiv : (j:ℝ) ≤ (M:ℝ)*j/a := (le_div_iff₀ hap).mpr hMj
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hweight r) (pow_nonneg (by positivity) _)
    · intro D
      have he := finite_exponential_sum_bound hσ0 (show σ0 ≤ σ0+a by linarith) D
      apply he.trans
      calc
        _ = (1/(Real.exp σ0-1))*Real.exp ((σ0+a)*D) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hrecC (Real.exp_pos _).le
    · intro q
      exact source_path_shift_factorial_budget M p j r q hM a ha.1
    · intro factors i k q horder hExp hc
      exact source_rational_shift_path_bound factors j r i k q horder hExp hc
    · intro v pchild hpp hrv
      exact source_path_child_weight_bound M p pchild r v j a ha.1 haM hpp hrv

end WP.HigherOrder.V5
