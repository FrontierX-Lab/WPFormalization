import Papers.WP.Proof.Marked.LinearBoundaryLayer

/-! The genuine leading adjacent kernel tail and the combined positive
recursion give the sharp adjacent error at order two. -/

noncomputable section
namespace WP
open Set Filter
open scoped Topology

theorem first_degree_adjacent_linear_markings (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < C ∧ ∀ g p : ℕ,
      2 ≤ g → 1 ≤ p → (p:ℝ)+2 ≤ η*(complexity g p:ℝ) →
      ∀ t : ℕ, ∀ d : List ℕ, (t::d).length=p →
      (((t::d).sum:ℝ) ≤ (complexity g p:ℝ)/2) → ∀ Y ∈ Icc (0:ℝ) y₀,
      |(profile P g (t::d) Y-profile P g ((t+1)::d) Y)-
        (degreeCorrection ((t+1)::d) Y-degreeCorrection (t::d) Y)/(complexity g p:ℝ)| ≤
      C*((p:ℝ)+2)^2*(((t::d).sum:ℝ)+1)^3/(complexity g p:ℝ)^2 := by
  obtain ⟨η,L,hη,hηq,hL,hLayer⟩ := linear_boundary_layer_error P
  obtain ⟨M,hM,hMoment⟩ := Analysis.weight_polynomial_prefix_uniform 3
  obtain ⟨T,hT,hLeading⟩ := leading_adjacent_prefix_error_linear_markings
  refine ⟨η,L*M+T,hη,hηq,by positivity,?_⟩
  intro g p hg2 hp hWin t d hd hsmall Y hY
  let K : ℝ := (p:ℝ)+2
  have hKP : (p:ℝ)+4 ≤ K^2 := by
    have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
    unfold K
    nlinarith only [hp0,sq_nonneg (p:ℝ)]
  have hdlen : d.length+1=p := by simpa only [List.length_cons] using hd
  let h : ℝ := complexity g p
  let N := deficit g (t::d)+1
  have hh1 : 1 ≤ h := by dsimp [h];exact_mod_cast (show 1≤complexity g p by unfold complexity;omega)
  have hhp : 0<h := by linarith
  have hsmallNat : 2*(t::d).sum ≤ complexity g p := by exact_mod_cast (show 2*((t::d).sum:ℝ) ≤ (complexity g p:ℝ) by linarith)
  have had : (t::d).sum ≤ dimension g p := by simp only [complexity,dimension] at hsmallNat ⊢;omega
  have hN : h/2 ≤ (N:ℝ)+1 := by
    have hi : complexity g p ≤ 2*(N+1) := by
      dsimp [N]
      unfold deficit
      rw [hd]
      simp only [complexity,dimension] at hsmallNat ⊢
      omega
    dsimp [h]
    have hi' : (complexity g p:ℝ) ≤ 2*((N:ℝ)+1) := by exact_mod_cast hi
    linarith
  let a := fun l : ℕ => (4:ℝ)^g*normalizedChildren P g (t+l) (d.map Int.ofNat) Y/W P g p Y
  let b := fun l : ℕ => (A Y/h)*zeroCountLayer t d l
  have hrec : profile P g (t::d) Y-profile P g ((t+1)::d) Y=
      ∑ l ∈ Finset.range N, weight Y l*a l := by
    have hi := profile_adjacent_degree_difference P g t d (by omega) Y hY
      (by unfold complexity;omega) (by rwa [hdlen])
    rw [hdlen] at hi
    exact hi
  have herr : |(∑ l ∈ Finset.range N, weight Y l*a l)-
      (∑ l ∈ Finset.range N, (A Y/h)*(weight Y l*zeroCountLayer t d l))| ≤
      (L*M)*K^2*(((t::d).sum:ℝ)+1)^3/h^2 := by
    calc _ = |∑ l ∈ Finset.range N, weight Y l*(a l-b l)| := by
           congr 1
           rw [←Finset.sum_sub_distrib]
           apply Finset.sum_congr rfl
           intro l hl
           dsimp [b]
           ring
         _ ≤ ∑ l ∈ Finset.range N, |weight Y l*(a l-b l)| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ l ∈ Finset.range N, weight Y l*(L*K^2*(((t::d).sum:ℝ)+l+1)^3/h^2) := by
           apply Finset.sum_le_sum
           intro l hl
           rw [abs_mul,abs_of_nonneg (weight_nonneg Y hY l)]
           exact mul_le_mul_of_nonneg_left (hLayer g p hg2 hp hWin t d hd l Y hY) (weight_nonneg Y hY l)
         _ = (L*K^2/h^2)*(∑ l ∈ Finset.range N, (((t::d).sum:ℝ)+l+1)^3*weight Y l) := by
           rw [Finset.mul_sum]
           apply Finset.sum_congr rfl
           intro l hl
           ring
         _ ≤ (L*K^2/h^2)*(M*(((t::d).sum:ℝ)+1)^3) := mul_le_mul_of_nonneg_left
           (hMoment Y hY (t::d).sum N) (by positivity)
         _ = _ := by ring
  have ht₀ := hLeading p h hh1 t d hd N hN Y hY
  have ht := ht₀.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hKP hT.le) (by positivity : 0 ≤ (((t::d).sum:ℝ)+1)^3))
    (sq_nonneg h))
  rw [hrec]
  calc _ ≤ |(∑ l ∈ Finset.range N, weight Y l*a l)-
          (∑ l ∈ Finset.range N, (A Y/h)*(weight Y l*zeroCountLayer t d l))|+
          |(∑ l ∈ Finset.range N, (A Y/h)*(weight Y l*zeroCountLayer t d l))-
            (degreeCorrection ((t+1)::d) Y-degreeCorrection (t::d) Y)/h| :=
           abs_sub_le _ _ _
       _ ≤ (L*M)*K^2*(((t::d).sum:ℝ)+1)^3/h^2+T*K^2*(((t::d).sum:ℝ)+1)^3/h^2 := add_le_add herr ht
       _ = _ := by ring

end WP
