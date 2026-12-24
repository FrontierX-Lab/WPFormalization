import Papers.WP.Proof.Spectral.Huang.LeadingVolume.LocalShiftedVolumeAssembly
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.PhysicalBoundarySecondOrder
import Papers.WP.Proof.Spectral.Huang.LeadingVolume.UniformBoundaryFirstRemainder

/-! The exact order-one specialization of the local shifted WP volume
estimate, including both original inverse-limit coefficients. -/

noncomputable section
universe u v
namespace WP.V5.Spectral.LeadingPantsVolumeProof
open WP WP.External WP.HigherOrder WP.V5.Spectral.RetainedProof PowerSeries Finset

set_option maxHeartbeats 800000 in
-- The two true boundary remainders use different numerical normalizations.
theorem physical_boundary_linear_expansion_through_two {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) : PhysicalBoundaryLinearExpansionOn G (· ≤ 2) := by
  obtain ⟨η₁,B,hη₁,hB,hFirst⟩ := wpVolume_linear_boundary_first_remainder G
  obtain ⟨η₂,D,hη₂,_,hD,hCoeff,hSecond⟩ := actual_boundary_profile_linear_second_order G
  obtain ⟨c,hc⟩ := exists_nat_gt (6*D+B+2/η₂+1/η₁+2)
  have hη₁i : 0 < 1/η₁ := by positivity
  have hη₂i : 0 < 2/η₂ := by positivity
  have hc2 : (2:ℝ) ≤ c := by linarith
  have hcN : 2 ≤ c := by exact_mod_cast hc2
  refine ⟨c,hcN,?_⟩
  intro p hp x hx
  let Q₀ := physicalBoundaryProfileCoefficient P p x 0
  let Q₁ := physicalBoundaryProfileCoefficient P p x 1
  let T : Series := PowerSeries.mk fun j => if j=0 then Q₀ else if j=1 then Q₁/2 else 0
  refine ⟨T,?_⟩
  intro J g hJ hJ2
  let A := ((c*(J+1):ℕ):ℝ)^c*((p:ℝ)+1)
  let W := (1+∑ i,x i)^2
  let E := Real.exp ((∑ i,x i)/2)
  change A ≤ (g:ℝ) → _
  intro hAg
  have hE : 0 < E := Real.exp_pos _
  have hX : 0 ≤ ∑ i,x i := sum_nonneg fun i _ => hx i
  have hW1 : 1 ≤ W := by unfold W; nlinarith only [hX,sq_nonneg (∑ i,x i)]
  have hW : 0 ≤ W := sq_nonneg _
  have hPc : 1 ≤ (p:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg p)
  have hcA : (c:ℝ)*((p:ℝ)+1) ≤ A := by
    unfold A
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hcB : (c:ℝ) ≤ ((c*(J+1):ℕ):ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg J))
    have hcOne : (1:ℝ) ≤ ((c*(J+1):ℕ):ℝ) := (show (1:ℝ) ≤ c by linarith).trans hcB
    exact hcB.trans (by simpa only [pow_one] using pow_le_pow_right₀ hcOne (show 1 ≤ c by omega))
  have hcg : (c:ℝ)*((p:ℝ)+1) ≤ (g:ℝ) := hcA.trans hAg
  have hg : 2 ≤ g := by
    have hh : (c:ℝ) ≤ (c:ℝ)*((p:ℝ)+1) := le_mul_of_one_le_right (by positivity) hPc
    exact_mod_cast hc2.trans (hh.trans hcg)
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  let h : ℝ := complexity g p
  have hhg : (g:ℝ) ≤ h := by
    unfold h
    exact_mod_cast (show g ≤ complexity g p by unfold complexity; omega)
  have hh0 : 0 < h := hg0.trans_le hhg
  have hWin₁ : (p:ℝ) ≤ η₁*(g:ℝ) := by
    have hcη : 1/η₁ ≤ (c:ℝ) := by linarith
    have he := (mul_le_mul_of_nonneg_right hcη (by positivity : 0 ≤ (p:ℝ)+1)).trans hcg
    rw [one_div, inv_mul_eq_div] at he
    have hh := (div_le_iff₀ hη₁).mp he
    linarith only [hh]
  have hWin₂ : (p:ℝ)+2 ≤ η₂*h := by
    have hcη : 2/η₂ ≤ (c:ℝ) := by linarith
    have he := (mul_le_mul_of_nonneg_right hcη (by positivity : 0 ≤ (p:ℝ)+1)).trans
      (hcg.trans hhg)
    rw [div_mul_eq_mul_div] at he
    have hh := (div_le_iff₀ hη₂).mp he
    linarith only [hh,Nat.cast_nonneg (α := ℝ) p]
  have hQ₀ : |Q₀| ≤ E := by
    unfold Q₀
    rw [physicalBoundaryProfileCoefficient_zero, abs_of_nonneg]
    · exact boundaryFactor_zero_product_le_exp p x hx
    · exact prod_nonneg fun i _ => (boundaryFactor_pos 0 (x i)).le
  have hQ₁ : |Q₁| ≤ D*((p:ℝ)+2)*W*E := hCoeff p x hx
  have hSize : (p:ℝ)+2 ≤ 2*((p:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) p]
  have hDC : D*((p:ℝ)+1) ≤ A := (mul_le_mul_of_nonneg_right
    (by linarith : D ≤ c) (by positivity)).trans hcA
  have hBC : B*((p:ℝ)+1) ≤ A := (mul_le_mul_of_nonneg_right
    (by linarith : B ≤ c) (by positivity)).trans hcA
  have hA : 0 ≤ A := by unfold A; positivity
  let b := wpVolume G g p x/cuspVolume G g p
  have hFirst' : |b-Q₀| ≤ E*(A*W/(g:ℝ)) := by
    have hb := hFirst g p hg hp hWin₁ x hx
    rw [← physicalBoundaryProfileCoefficient_zero P p x] at hb
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBC hg0.le) hW) hE.le
    exact hb.trans (hm.trans_eq (by ring))
  have hSecond' : |b-(Q₀+Q₁/h)| ≤ D*((p:ℝ)+2)^2*W^2/h^2*E := by
    have he := hSecond g p hg hp hWin₂ x hx
    convert he using 1
    unfold W
    ring
  have hH : h=2*(g:ℝ)+p-2 := by
    unfold h complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hDiff : |1/h-1/(2*(g:ℝ))| ≤ ((p:ℝ)+2)/(2*(g:ℝ)^2) := by
    have he : 1/h-1/(2*(g:ℝ)) = (2-(p:ℝ))/(2*(g:ℝ)*h) := by
      have hm : 2*(g:ℝ)-h=2-(p:ℝ) := by linarith only [hH]
      field_simp [hg0.ne',hh0.ne']
      linarith only [hm]
    have hpabs : |2-(p:ℝ)| ≤ (p:ℝ)+2 := by
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p]
    rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*(g:ℝ)*h)]
    exact (div_le_div_of_nonneg_right hpabs (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith only [mul_le_mul_of_nonneg_left hhg hg0.le]))
  have hCorr : |(Q₀+Q₁/h)-(Q₀+Q₁/2/(g:ℝ))| ≤
      D*((p:ℝ)+2)^2*W^2/(g:ℝ)^2*E := by
    rw [show (Q₀+Q₁/h)-(Q₀+Q₁/2/(g:ℝ)) = Q₁*(1/h-1/(2*(g:ℝ))) by ring, abs_mul]
    have hm := mul_le_mul hQ₁ hDiff (abs_nonneg _) (by positivity : 0 ≤ D*((p:ℝ)+2)*W*E)
    apply hm.trans
    have hw := le_mul_of_one_le_right hW hW1
    have hh := mul_le_mul_of_nonneg_left hw (show 0 ≤ D*((p:ℝ)+2)^2*E/(g:ℝ)^2 by positivity)
    calc
      _ = (D*((p:ℝ)+2)^2*E/(g:ℝ)^2)*(W/2) := by ring
      _ ≤ (D*((p:ℝ)+2)^2*E/(g:ℝ)^2)*W :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := hh.trans_eq (by ring)
  have hE₂ : |b-(Q₀+Q₁/2/(g:ℝ))| ≤ E*(A*W/(g:ℝ))^2 := by
    have hBase : |b-(Q₀+Q₁/h)| ≤ D*((p:ℝ)+2)^2*W^2/(g:ℝ)^2*E := hSecond'.trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hg0)
        (pow_le_pow_left₀ hg0.le hhg 2)) hE.le)
    apply ((abs_sub_le _ _ _).trans (add_le_add hBase hCorr)).trans
    have hDC' : 8*D ≤ (c:ℝ)^2 := by
      have hcD : 6*D+2 ≤ (c:ℝ) := by linarith
      have he := mul_le_mul_of_nonneg_left hc2 (show 0 ≤ (c:ℝ) by positivity)
      nlinarith only [hcD,he,hD.le]
    have hA2 : 2*D*((p:ℝ)+2)^2 ≤ A^2 := by
      have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSize 2)
        (show 0 ≤ 2*D by positivity)
      calc
        _ ≤ 8*D*((p:ℝ)+1)^2 := hb.trans_eq (by ring)
        _ ≤ (c:ℝ)^2*((p:ℝ)+1)^2 := mul_le_mul_of_nonneg_right hDC' (sq_nonneg _)
        _ = ((c:ℝ)*((p:ℝ)+1))^2 := (mul_pow _ _ _).symm
        _ ≤ A^2 := pow_le_pow_left₀ (by positivity) hcA 2
    have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA2 (sq_nonneg W)) (sq_nonneg (g:ℝ))) hE.le
    calc
      _ = (2*D*((p:ℝ)+2)^2)*W^2/(g:ℝ)^2*E := by ring
      _ ≤ A^2*W^2/(g:ℝ)^2*E := hh
      _ = _ := by rw [div_pow, mul_pow]; ring
  change (∀ j ≤ J, |PowerSeries.coeff j T| ≤ E*(A*W)^j) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ J → |b-truncationValue T k (1/(g:ℝ))| ≤ E*(A*W/(g:ℝ))^k)
  constructor
  · intro j hj
    by_cases h0 : j=0
    · subst j
      simpa [T] using hQ₀
    · by_cases h1 : j=1
      · subst j
        simp only [T,PowerSeries.coeff_mk,Nat.one_ne_zero,ite_false,ite_true,pow_one]
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have h : D*((p:ℝ)+2) ≤ 2*A := by
          nlinarith only [hDC,mul_le_mul_of_nonneg_left hSize hD.le]
        apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        exact hQ₁.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hW)
          hE.le).trans_eq (by ring))
      · simp only [T,PowerSeries.coeff_mk,h0,h1,ite_false,abs_zero]
        positivity
  · intro k hk hkJ
    by_cases h1 : k=1
    · subst k
      simpa [truncationValue,T] using hFirst'
    · have h2 : k=2 := by omega
      subst k
      have he : truncationValue T 2 (1/(g:ℝ)) = Q₀+Q₁/2/(g:ℝ) := by
        simp [truncationValue,T,Finset.sum_range_succ]
        ring
      rwa [he]

/-- Exact `J = 1` instance of Huang's local shifted-volume estimate. -/
theorem local_shifted_volume_classical_order_one {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ (H₀ δ n z ℓ : ℕ) (x : Fin ℓ → ℝ),
      1 ≤ δ → 1 ≤ z+ℓ → z+ℓ+δ=n+2*H₀ → (∀ i, 0 ≤ x i) →
      let L := 1+H₀+δ+1
      (∀ g : ℕ, (((c*L:ℕ):ℝ)^c*(n+1:ℝ) ≤ g) →
        |localShiftedRatio G n H₀ z ℓ x g-
          ((8*Real.pi^2)^δ*(g:ℝ)^δ)⁻¹*
            (∑ j ∈ range (1+1), localShiftedCoefficient G n H₀ δ z ℓ x j/(g:ℝ)^j)| ≤
          (1/(g:ℝ)^(δ+1+1))*(n+1:ℝ)^(1+1)*
            (((c*L:ℕ):ℝ)^(c*(1+1)))*(1+∑ i,x i)^(2*1+2)*Real.exp ((∑ i,x i)/2)) ∧
      ∀ j : ℕ, j ≤ 1 →
        |localShiftedCoefficient G n H₀ δ z ℓ x j| ≤
          (n+1:ℝ)^j*(((c*L:ℕ):ℝ)^(c*j))*(1+∑ i,x i)^(2*j)*Real.exp ((∑ i,x i)/2) := by
  obtain ⟨c,hc,h⟩ := local_shifted_volume_classical_on_boundary_orders G (· ≤ 2)
    (physical_boundary_linear_expansion_through_two G)
  exact ⟨c,hc,fun H δ n z l x hδ hp hDim hx =>
    h 1 H δ n z l x hδ hp hDim hx (fun k hk => Nat.succ_le_succ hk)⟩

end WP.V5.Spectral.LeadingPantsVolumeProof
