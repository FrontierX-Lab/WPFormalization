import Papers.WP.Proof.Marked.CuspPolynomialInverse
import Papers.WP.Proof.HigherOrder.HierarchyIdentities
import Mathlib.Algebra.Polynomial.Roots

/-! The genuine genus descent recovers the two low marking counts from
the same polynomials as the high-marking recursion. -/

noncomputable section
namespace WP.HigherOrder
open Finset PowerSeries

lemma series_cusp_polynomial_add_markings (F : ℕ → Series) (a K : ℕ)
    (hF : SeriesCuspPolynomialThrough F K) :
    SeriesCuspPolynomialThrough (fun n => F (n+a)) K := by
  intro i hi
  obtain ⟨q,hq,he⟩ := hF i hi
  let A : Polynomial ℝ := Polynomial.X+Polynomial.C (a:ℝ)
  have ha : A.natDegree ≤ 1 := by
    exact Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp)
  refine ⟨q.comp A,(Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul_left q.natDegree ha).trans_eq (Nat.mul_one _))).trans hq,?_⟩
  intro n
  simpa only [A,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    Nat.cast_add] using he (n+a)

theorem series_cusp_polynomial_extend_genus_boundary (C G : ℕ → Series) (K : ℕ)
    (hC : SeriesCuspPolynomialThrough C K)
    (hUnit : ∀ n, constantCoeff (C n) = 1)
    (hHigh : SeriesCuspPolynomialThrough (fun n => G (n+2)) K)
    (hDesc : ∀ n, AgreeBelow (K+1) (G n) (descendGenus C (G (n+1)) n)) :
    SeriesCuspPolynomialThrough G K := by
  classical
  choose q hq he using hHigh
  let A : Polynomial ℝ := Polynomial.X-Polynomial.C 2
  have hA : A.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  let Q (i : ℕ) : Polynomial ℝ := if hi : i ≤ K then (q i hi).comp A else 0
  let G₀ (n : ℕ) : Series := PowerSeries.mk fun i => (Q i).eval (n:ℝ)
  have hG₀ : SeriesCuspPolynomialThrough G₀ K := by
    intro i hi
    refine ⟨Q i,?_,?_⟩
    · simp only [Q,dite_eq_left hi]
      exact (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hA).trans_eq
        (Nat.mul_one _))).trans (hq i hi)
    · intro n
      simp only [G₀,PowerSeries.coeff_mk]
  have hG₀High (n : ℕ) (hn : 2 ≤ n) : AgreeBelow (K+1) (G₀ n) (G n) := by
    intro i hi
    have hi' : i ≤ K := Nat.le_of_lt_succ hi
    have hcast : (n:ℝ)-2 = ((n-2:ℕ):ℝ) := by rw [Nat.cast_sub hn,Nat.cast_ofNat]
    simp only [G₀,PowerSeries.coeff_mk,Q,dite_eq_left hi',A,Polynomial.eval_comp,
      Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,hcast]
    simpa only [Nat.sub_add_cancel hn] using he i hi' (n-2)
  let D (n : ℕ) := descendGenus C (G₀ (n+1)) n
  have hD : SeriesCuspPolynomialThrough D K := by
    unfold D descendGenus
    apply series_cusp_polynomial_mul
    · apply series_cusp_polynomial_mul
      · simpa only [zero_mul,add_zero] using series_cusp_polynomial_affine_shift
          (fun n => G₀ (n+1)) K (-1) 0 (series_cusp_polynomial_add_markings G₀ 1 K hG₀)
      · exact series_cusp_polynomial_add_markings C 2 K hC
    · exact series_cusp_polynomial_inverse C K hUnit hC
  have hHighDesc (n : ℕ) (hn : 2 ≤ n) : AgreeBelow (K+1) (G₀ n) (D n) := by
    intro i hi
    have hEq := descendGenus_agree (c₁ := C) (c₂ := C) (fun _ _ _ => rfl) (hG₀High (n+1) (by omega)) n
    exact (hG₀High n hn i hi).trans ((hDesc n i hi).trans (hEq i hi).symm)
  have hAllDesc (n : ℕ) : AgreeBelow (K+1) (G₀ n) (D n) := by
    intro i hi
    have hi' : i ≤ K := Nat.le_of_lt_succ hi
    obtain ⟨a,_,ha⟩ := hG₀ i hi'
    obtain ⟨b,_,hb⟩ := hD i hi'
    have heq (m : ℕ) (hm : 2 ≤ m) : a.eval (m:ℝ)=b.eval (m:ℝ) :=
      (ha m).trans ((hHighDesc m hm i hi).trans (hb m).symm)
    have hPoly : a = b := by
      apply Polynomial.eq_of_infinite_eval_eq
      let h : ℕ → ℝ := fun s => ((s+2:ℕ):ℝ)
      have hh : Function.Injective h := by
        intro x y hs
        change ((x+2:ℕ):ℝ) = ((y+2:ℕ):ℝ) at hs
        have hj : x+2=y+2 := Nat.cast_injective hs
        omega
      apply (Set.infinite_range_of_injective hh).mono
      rintro _ ⟨m,rfl⟩
      exact heq (m+2) (by omega)
    rw [← ha n,hPoly,hb n]
  have hStep (n : ℕ) (hNext : AgreeBelow (K+1) (G₀ (n+1)) (G (n+1))) :
      AgreeBelow (K+1) (G₀ n) (G n) := by
    intro i hi
    have hEq := descendGenus_agree (c₁ := C) (c₂ := C) (fun _ _ _ => rfl) hNext n
    exact (hAllDesc n i hi).trans ((hEq i hi).trans (hDesc n i hi).symm)
  have hAll (n : ℕ) : AgreeBelow (K+1) (G₀ n) (G n) := by
    rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl|rfl|hn
    · exact hStep 0 (hStep 1 (hG₀High 2 le_rfl))
    · exact hStep 1 (hG₀High 2 le_rfl)
    · exact hG₀High n hn
  intro i hi
  obtain ⟨q',hq',he'⟩ := hG₀ i hi
  exact ⟨q',hq',fun n => (he' n).trans (hAll n i (Nat.lt_succ_of_le hi))⟩

end WP.HigherOrder
