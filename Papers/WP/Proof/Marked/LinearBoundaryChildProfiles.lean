import Papers.WP.Proof.Marked.LinearGenusFirstOrder
import Papers.WP.Proof.Marked.FirstDegreeChildren

/-! The actual merger and handle children keep a uniform first profile bound
when the number of markings grows linearly with the parent complexity. -/

noncomputable section
namespace WP
open Set

theorem profile_child_linear_marking_bound (P : PsiTheory) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < C ∧ ∀ g p : ℕ, 2 ≤ g → 1 ≤ p →
      (p:ℝ)+2 ≤ η*(complexity g p:ℝ) →
      ∀ t : ℕ, ∀ d : List ℕ, (t::d).length=p → ∀ l : ℕ, ∀ Y ∈ Icc (0:ℝ) y₀,
      (∀ j < d.length,
        |(if 1 ≤ t+d[j]!+l then profile P g (mergerProfile t d l j) Y else 0) -
          (if 1 ≤ t+d[j]!+l then 1 else 0)| ≤
          C*((p:ℝ)+2)*(((t::d).sum:ℝ)+l+1)^2/(complexity g p:ℝ)) ∧
      (∀ u ∈ Finset.range (t+l-1),
        |1-profile P (g-1) (contractionProfile t d l u) Y| ≤
          C*((p:ℝ)+2)*(((t::d).sum:ℝ)+l+1)^2/(complexity g p:ℝ)) := by
  obtain ⟨η₀, C, hη, hηone, hC, hP⟩ := profile_linear_markings_first_order P
  let η := η₀/4
  refine ⟨η, 2*C, by positivity, by unfold η; linarith, by positivity, ?_⟩
  intro g p hg hp hwin t d hd l Y hY
  let h : ℝ := complexity g p
  let D : ℝ := ((t::d).sum:ℝ)+l+1
  have hh : 0 < h := by
    unfold h
    exact_mod_cast (show 0 < complexity g p by unfold complexity; omega)
  have hh2 : 2 ≤ h := by
    unfold h
    exact_mod_cast (show 2 ≤ complexity g p by unfold complexity; omega)
  have hD : 1 ≤ D := (le_add_of_nonneg_left (by positivity : 0 ≤ ((t::d).sum:ℝ)+l))
  have hChild (g' p' : ℕ) (hp' : 1 ≤ p') (hs : Stable g' p')
      (hpSize : p' ≤ p+1) (hhEq : (complexity g' p':ℝ) = h-1)
      (v : List ℕ) (hv : v.length=p') (hvD : (v.sum:ℝ) ≤ D-1) :
      |1-profile P g' v Y| ≤
        (2*C)*((p:ℝ)+2)*D^2/h := by
    have hCWin : (p':ℝ) ≤ η₀*(complexity g' p':ℝ) := by
      rw [hhEq]
      have hSize : (p':ℝ) ≤ ((p+1:ℕ):ℝ) := by exact_mod_cast hpSize
      push_cast at hSize
      have h1 : η₀/4*h ≤ η₀*(h-1) := by
        have hz := mul_nonneg hη.le (show 0 ≤ 3*h-4 by linarith)
        nlinarith only [hz]
      exact (show (p':ℝ) ≤ (p:ℝ)+2 by linarith).trans (hwin.trans h1)
    have he := hP g' p' hp' hs hCWin Y hY v hv
    rw [abs_of_nonneg he.1]
    apply (he.2.trans (min_le_right _ _)).trans
    rw [hhEq]
    have hv0 : 0 ≤ (v.sum:ℝ) := Nat.cast_nonneg _
    have hSize : (p':ℝ) ≤ (p:ℝ)+1 := by exact_mod_cast hpSize
    have hBound : (v.sum:ℝ)*((v.sum:ℝ)+p'+1) ≤ ((p:ℝ)+2)*D^2 := by
      have h₁ : (v.sum:ℝ) ≤ D := by linarith
      have h₂ : (v.sum:ℝ)+p'+1 ≤ ((p:ℝ)+2)*D := by
        have h₀ := mul_nonneg (show 0 ≤ (p:ℝ)+1 by positivity) (show 0 ≤ D-1 by linarith)
        nlinarith only [hSize,hvD,h₀]
      exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)
    have hInv : 1/(h-1) ≤ 2/h := by
      apply (div_le_div_iff₀ (by linarith) hh).mpr
      linarith
    calc
      _ = (C*((v.sum:ℝ)*((v.sum:ℝ)+p'+1)))*(1/(h-1)) := by ring
      _ ≤ (C*(((p:ℝ)+2)*D^2))*(2/h) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBound hC.le) hInv
          (div_nonneg (by norm_num) (by linarith))
          (mul_nonneg hC.le (mul_nonneg (by positivity) (sq_nonneg D)))
      _ = _ := by ring
  constructor
  · intro j hj
    by_cases hn : 1 ≤ t+d[j]!+l
    · rw [ite_eq_left hn, ite_eq_left hn, abs_sub_comm]
      have hlen : (mergerProfile t d l j).length=p-1 := by
        simp only [mergerProfile,List.length_cons,List.length_eraseIdx_of_lt hj]
        simp only [List.length_cons] at hd
        omega
      have hSum : (mergerProfile t d l j).sum ≤ (t::d).sum+l := by
        have hs : d[j]!+(d.eraseIdx j).sum=d.sum := by
          simpa only [getElem!_pos d j hj, List.sum_cons] using
            (List.getElem_cons_eraseIdx_perm hj).sum_eq
        simp only [mergerProfile,List.sum_cons]
        omega
      have he : (complexity g (p-1):ℝ) = h-1 := by
        have e : complexity g (p-1)+1 = complexity g p := by
          unfold complexity
          simp only [List.length_cons] at hd
          omega
        have er : (complexity g (p-1):ℝ)+1 = (complexity g p:ℝ) := by exact_mod_cast e
        unfold h
        linarith
      have hV : ((mergerProfile t d l j).sum:ℝ) ≤ D-1 := by
        have hs : ((mergerProfile t d l j).sum:ℝ) ≤ ((t::d).sum:ℝ)+(l:ℝ) := by
          exact_mod_cast hSum
        unfold D
        linarith
      exact hChild g (p-1) (by simp only [List.length_cons] at hd; omega)
        (by unfold Stable; omega) (by omega) he _ hlen hV
    · rw [ite_eq_right hn, ite_eq_right hn, sub_self, abs_zero]
      positivity
  · intro u hu
    have hlen : (contractionProfile t d l u).length=p+1 := by
      simp only [contractionProfile,List.length_cons]
      simp only [List.length_cons] at hd
      omega
    have hSum : (contractionProfile t d l u).sum ≤ (t::d).sum+l := by
      have he := Finset.mem_range.mp hu
      simp only [contractionProfile,List.sum_cons]
      omega
    have he : (complexity (g-1) (p+1):ℝ) = h-1 := by
      have e : complexity (g-1) (p+1)+1 = complexity g p := by unfold complexity; omega
      have er : (complexity (g-1) (p+1):ℝ)+1 = (complexity g p:ℝ) := by exact_mod_cast e
      unfold h
      linarith
    have hV : ((contractionProfile t d l u).sum:ℝ) ≤ D-1 := by
      have hs : ((contractionProfile t d l u).sum:ℝ) ≤ ((t::d).sum:ℝ)+(l:ℝ) := by
        exact_mod_cast hSum
      unfold D
      linarith
    exact hChild (g-1) (p+1) (by omega) (by unfold Stable; omega) le_rfl he _ hlen hV

end WP
