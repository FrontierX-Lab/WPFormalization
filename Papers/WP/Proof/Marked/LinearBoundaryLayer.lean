import Papers.WP.Proof.Marked.LinearBoundaryChildProfiles
import Papers.WP.Proof.Marked.LinearBoundaryPrefactors
import Papers.WP.Proof.Marked.FirstDegreeLeading
import Papers.WP.Proof.Analysis.FiniteProfileError

/-! The original positive-recursion layer has a uniform cubic degree error
with quadratic marking dependence at second order. -/

noncomputable section
namespace WP
open Set

set_option maxHeartbeats 1000000 in
-- The direct comparison expands all three exact child sums.
theorem linear_boundary_layer_error (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < C ∧ ∀ g p : ℕ,
      2 ≤ g → 1 ≤ p → (p:ℝ)+2 ≤ η*(complexity g p:ℝ) →
      ∀ t : ℕ, ∀ d : List ℕ, (t::d).length=p → ∀ l : ℕ, ∀ Y ∈ Icc (0:ℝ) y₀,
        |(4:ℝ)^g*normalizedChildren P g (t+l) (d.map Int.ofNat) Y/W P g p Y-
          (A Y/(complexity g p:ℝ))*zeroCountLayer t d l| ≤
          C*((p:ℝ)+2)^2*(((t::d).sum:ℝ)+l+1)^3/(complexity g p:ℝ)^2 := by
  obtain ⟨η₁,E₀,R,hη₁,hηq,hE₀,hR,hPref⟩ := linear_boundary_prefactors P
  obtain ⟨η₂,Q₀,hη₂,_,hQ₀,hChild⟩ := profile_child_linear_marking_bound P
  obtain ⟨η₃,S₀,hη₃,_,hS₀,hSep⟩ := separating_linear_markings_bounds P
  let η := min η₁ (min η₂ η₃)
  have hη₁' : η ≤ η₁ := min_le_left _ _
  have hη₂' : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃' : η ≤ η₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,2*R*Q₀+2*E₀+S₀,by unfold η; positivity,hη₁'.trans hηq,by positivity,?_⟩
  intro g p hg2 hp hWin t d hd l Y hY
  have hdlen : d.length+1=p := by simpa only [List.length_cons] using hd
  let h : ℝ := complexity g p
  let B : ℝ := ((t::d).sum:ℝ)+l+1
  have hh : 0 < h := by
    unfold h
    exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  have hB : 1 ≤ B := by dsimp [B];linarith [Nat.cast_nonneg (α := ℝ) (t::d).sum, Nat.cast_nonneg (α := ℝ) l]
  let K : ℝ := (p:ℝ)+2
  let Q := Q₀*K
  let E := E₀*K
  let S := S₀*K^2
  have hK : 2 ≤ K := le_add_of_nonneg_left (Nat.cast_nonneg p)
  have hQ : 0 < Q := mul_pos hQ₀ (by linarith)
  have hE : 0 < E := mul_pos hE₀ (by linarith)
  have hS : 0 < S := mul_pos hS₀ (sq_pos_of_pos (by linarith))
  let r₁ := W P g (p-1) Y/W P g p Y
  let r₂ := W P (g-1) (p+1) Y/W P g p Y
  obtain ⟨hr₁,hr₂,he₁,he₂,hr₁b,hr₂b⟩ := hPref g p hg2 hp
    (hWin.trans (mul_le_mul_of_nonneg_right hη₁' hh.le)) Y hY
  obtain ⟨hqm,hqn⟩ := hChild g p hg2 hp
    (hWin.trans (mul_le_mul_of_nonneg_right hη₂' hh.le)) t d hd l Y hY
  let coeff := fun j : ℕ => 2*(d[j]!:ℝ)+1
  let f := fun j : ℕ => if 1 ≤ t+d[j]!+l then profile P g (mergerProfile t d l j) Y else 0
  let bfun := fun j : ℕ => if 1 ≤ t+d[j]!+l then (1:ℝ) else 0
  let a := ∑ j ∈ Finset.range d.length, coeff j*f j
  let b := ∑ j ∈ Finset.range d.length, coeff j*bfun j
  let cm := ∑ j ∈ Finset.range d.length, coeff j
  let c := ∑ u ∈ Finset.range (t+l-1), profile P (g-1) (contractionProfile t d l u) Y
  let n : ℝ := (t+l-1:ℕ)
  let s := (1/2:ℝ)*(4:ℝ)^g*
      (∑ u ∈ Finset.range (t+l-1), ∑ j ∈ Finset.range (g+1),
        ∑ I ∈ (Finset.range d.length).powerset,
          normInt P j ((u:ℤ)::selected (d.map Int.ofNat) I) Y *
          normInt P (g-j) (((t:ℤ)+l-2-u)::selected (d.map Int.ofNat)
            ((Finset.range d.length) \ I)) Y)/W P g p Y
  have hcoeff (j : ℕ) : 0 ≤ coeff j := by dsimp [coeff];positivity
  have hcm : cm ≤ K*B := by
    have hsum : cm=2*(d.sum:ℝ)+d.length := merger_coefficient_sum d
    rw [hsum]
    have hdB : (d.sum:ℝ) ≤ B := by
      change (d.sum:ℝ) ≤ ((t::d).sum:ℝ)+(l:ℝ)+1
      simp only [List.sum_cons,Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) t,Nat.cast_nonneg (α := ℝ) l]
    have hlen : (d.length:ℝ) ≤ p := by exact_mod_cast (show d.length≤p by omega)
    have hpB : (p:ℝ) ≤ (p:ℝ)*B := le_mul_of_one_le_right (Nat.cast_nonneg _) hB
    dsimp [K]
    nlinarith
  have hb0 : 0 ≤ b := by
    apply Finset.sum_nonneg;intro j hj
    apply mul_nonneg (hcoeff j)
    dsimp [bfun];split_ifs <;> norm_num
  have hbcm : b ≤ cm := by
    apply Finset.sum_le_sum;intro j hj
    dsimp [bfun]
    split_ifs
    · simp
    · simpa using hcoeff j
  have hn0 : 0 ≤ n := by dsimp [n];positivity
  have hnB : n ≤ B := by
    dsimp [n,B]
    exact_mod_cast (show t+l-1 ≤ (t::d).sum+l+1 by simp only [List.sum_cons];omega)
  have hpoint (j : ℕ) (hj : j∈Finset.range d.length) : |f j-bfun j| ≤ Q*B^2/h := by
    exact hqm j (Finset.mem_range.mp hj)
  have hmerger : |a-b| ≤ Q*B^2/h*(K*B) := by
    have he := Analysis.finite_weighted_profile_error (Finset.range d.length) coeff f bfun
      1 (Q*B^2/h)
      (by norm_num) (fun j hj => hcoeff j) hpoint
    simp only [one_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_left hcm (by positivity))
  have hhandle : |c-n| ≤ Q*B^2/h*B := by
    have he := Analysis.finite_weighted_profile_error (Finset.range (t+l-1)) (fun _ => 1)
      (fun u => profile P (g-1) (contractionProfile t d l u) Y) (fun _ => 1) 1 (Q*B^2/h)
      (by norm_num) (by intros;norm_num) (by
        intro u hu
        rw [abs_sub_comm]
        exact hqn u hu)
    simp only [one_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left hnB (by positivity))
  have hsep : s ∈ Icc 0 (S*B/h^2) := by
    have hi := normalizedChildren_separating_bound P g t l d hg2 Y hY
    rw [hdlen] at hi
    refine ⟨hi.1,?_⟩
    have hWinS : (p:ℝ) ≤ η₃*h :=
      (show (p:ℝ) ≤ (p:ℝ)+2 by linarith).trans
        (hWin.trans (mul_le_mul_of_nonneg_right hη₃' hh.le))
    have hSp : separatingS P g p Y ≤ S/h^2 :=
      (hSep g p hp (by unfold Stable; omega) hWinS Y hY).1
    have hbn : ((t+l+1:ℕ):ℝ)/2 ≤ B := by
      have hi : ((t+l+1:ℕ):ℝ) ≤ B := by
        unfold B
        exact_mod_cast (show t+l+1 ≤ (t::d).sum+l+1 by simp only [List.sum_cons]; omega)
      linarith
    calc s ≤ ((t+l+1:ℕ):ℝ)/2*separatingS P g p Y := hi.2
         _ ≤ ((t+l+1:ℕ):ℝ)/2*(S/h^2) := mul_le_mul_of_nonneg_left hSp (by positivity)
         _ ≤ B*(S/h^2) := mul_le_mul_of_nonneg_right hbn (by positivity)
         _ = _ := by ring
  have hdecomp : (4:ℝ)^g*normalizedChildren P g (t+l) (d.map Int.ofNat) Y/W P g p Y =
      r₁*a+2*r₂*c+s := by
    have hi := normalizedChildren_scaled_decomposition P g t l d hg2 Y hY
    rw [hdlen] at hi
    simpa only [r₁,r₂,a,c,s,coeff,f,show d.length=p-1 by omega,
      show d.length+2=p+1 by omega,show p-1+2=p+1 by omega] using hi
  have hcount : zeroCountLayer t d l=b+2*n := rfl
  rw [hdecomp,hcount]
  have hLayer := Analysis.layer_first_order_error_bound (A Y) h B K R Q E S
    r₁ r₂ a b c n s hh hB (by linarith) hR.le hQ.le hE.le hS.le
    hr₁ hr₂ hr₁b hr₂b he₁ he₂ ⟨hb0,hbcm.trans hcm⟩ ⟨hn0,hnB⟩ hmerger hhandle hsep
  apply hLayer.trans
  have hK0 : 0 ≤ K := by linarith
  have hK2 : K*(K+2) ≤ 2*K^2 := by
    nlinarith only [mul_nonneg hK0 (sub_nonneg.mpr hK)]
  have hCoef : R*Q*(K+2)+E*(K+2)+S ≤ (2*R*Q₀+2*E₀+S₀)*K^2 := by
    have hq := mul_le_mul_of_nonneg_left hK2 (mul_nonneg hR.le hQ₀.le)
    have he := mul_le_mul_of_nonneg_left hK2 hE₀.le
    unfold Q E S
    nlinarith only [hq,he]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (by positivity)) (sq_nonneg h)

end WP
