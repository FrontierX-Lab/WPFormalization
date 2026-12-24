import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.KernelSums

set_option maxHeartbeats 5000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.V5 WP.HigherOrder.ComplexCanonical WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem separating_term_exact_norm_bound (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (C1 : ℝ) (hmom : PolynomialMomentControl Ω M C1) (z : ℂ) (hz : z ∈ Ω)
    (K : ℕ) (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c)
    (hg : ∀ i, 0 ≤ PowerSeries.coeff i g)
    (hc0 : ∀ p, constantCoeff (F.cusp p) = 1) (hg0 : ∀ p, constantCoeff (F.genus p) = 1)
    (hprofile : ∀ i ≤ K-1, ∀ v : List ℕ, 1 ≤ v.length →
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ profileOrderWeight (M : ℝ) i v^(2*i)*PowerSeries.coeff i e)
    (hcusp : ∀ i ≤ K-1, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.cusp p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i c)
    (hgenus : ∀ i ≤ K-1, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.genus p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i g)
    (P : PsiTheory) (u t : ℕ) (d : List ℕ) (I : Finset ℕ) (hI : I ⊆ Finset.range d.length)
    (hr : 2 ≤ 2*u+I.card) (_hrK : 2*u+I.card ≤ K) (B : ℝ) (hB : 0 ≤ B)
    (hsmall : ∀ v, ‖ComplexCanonical.smallW P kernelReferenceRoot z u (v::WP.HigherOrder.selectedNat d I)‖ ≤ B)
    (n : ℕ) (hn : n+(2*u+I.card) ≤ K) :
    ‖PowerSeries.coeff (n+(2*u+I.card))
      (ComplexCanonical.ratioSeries kernelReferenceRoot z F (d.length+1) u I.card *
        ComplexCanonical.coefficientSum (fun l => C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*
          ∑ v ∈ Finset.range (t+l-1), C (ComplexCanonical.smallW P kernelReferenceRoot z u (v::WP.HigherOrder.selectedNat d I))*
            complexityShift ((2*u+I.card : ℕ) : ℂ)
              (F.profile ((t+l-2-v)::WP.HigherOrder.selectedNat d ((Finset.range d.length)\I)))))‖ ≤
      C1*B*‖kernelA kernelReferenceRoot z‖^(2*u+I.card)*
        profileOrderWeight (M : ℝ) K (t::d)^(2*n+1)*
        PowerSeries.coeff n ((PowerSeries.exp ℝ)*(c^(2*u+I.card)*g^u*e)) := by
  let r := 2*u+I.card
  let S := profileOrderWeight (M : ℝ) K (t::d)
  let a := ratioCoreSeries F (d.length+1) u I.card
  let f : ℕ → PowerSeries ℂ := fun l => ∑ v ∈ Finset.range (t+l-1),
    C (ComplexCanonical.smallW P kernelReferenceRoot z u (v::WP.HigherOrder.selectedNat d I))*
      complexityShift (r : ℂ) (F.profile ((t+l-2-v)::WP.HigherOrder.selectedNat d ((Finset.range d.length)\I)))
  let Q := (PowerSeries.exp ℝ)*(c^r*g^u*e)
  let Bs := fun i => B*PowerSeries.coeff i Q
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hS1 : 1 ≤ S := by
    dsimp [S, profileOrderWeight]
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α:=ℝ) t, Nat.cast_nonneg (α:=ℝ) d.sum,
      Nat.cast_nonneg (α:=ℝ) d.length, mul_nonneg hM0 (Nat.cast_nonneg (α:=ℝ) K)]
  have hMj : (M : ℝ)*K ≤ S := by
    dsimp [S, profileOrderWeight]
    linarith [Nat.cast_nonneg (α:=ℝ) (t::d).sum, Nat.cast_nonneg (α:=ℝ) (t::d).length]
  have hKS : (K : ℝ) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg (α:=ℝ) K)]
  have hbase : scalarOrderWeight (M : ℝ) K (d.length+1) ≤ S := by
    dsimp [S, scalarOrderWeight, profileOrderWeight]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α:=ℝ) (t::d).sum]
  have hcard : I.card ≤ d.length := by simpa using Finset.card_le_card hI
  have hQ : ∀ i, 0 ≤ PowerSeries.coeff i Q := coeff_mul_nonneg exp_coeff_nonneg
    (coeff_mul_nonneg (coeff_mul_nonneg (coeff_pow_nonneg hc r) (coeff_pow_nonneg hg u)) he)
  have hBs : ∀ i ≤ n, 0 ≤ Bs i := fun i hi => mul_nonneg hB (hQ i)
  have ha : constantCoeff a ≠ 0 := by
    dsimp only [a]
    rw [actual_ratioCore_constant_one F _ _ _ hc0 hg0]
    norm_num
  have hf (i : ℕ) (hi : i ≤ n) (l : ℕ) :
      ‖PowerSeries.coeff i (a*f l)‖ ≤ Bs i*(S+(l : ℝ)+1)^(2*i+1) := by
    have hSl : (K : ℝ) ≤ S+(l : ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) l]
    have hSl0 : 0 ≤ S+(l : ℝ)+1 := (Nat.cast_nonneg K).trans hSl
    have hscalar (q : ℕ) (hq : 1 ≤ q) (hqr : q ≤ d.length+1+r) (v : ℕ) (hv : v ≤ i) :
        scalarOrderWeight (M : ℝ) v q ≤ S+(l : ℝ)+1 := by
      have hsc := scalar_order_weight_shift (M : ℝ) hM1 v K (d.length+1) q r hqr (by dsimp [r]; omega)
      exact (hsc.trans hbase).trans (by linarith [Nat.cast_nonneg (α:=ℝ) l])
    have hcu (b : ℕ) (hb : b ∈ Finset.range r) (v : ℕ) (hv : v ≤ i) :
        ‖PowerSeries.coeff v (F.cusp (d.length+1-I.card+b))‖ ≤
        (S+(l : ℝ)+1)^(2*v)*PowerSeries.coeff v c := by
      have hbr := Finset.mem_range.mp hb
      exact (hcusp v (by dsimp [r] at hbr; omega) _ (by omega)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (by unfold scalarOrderWeight; positivity)
          (hscalar _ (by omega) (by omega) v hv) _) (hc v))
    have hge (b : ℕ) (hb : b ∈ Finset.range u) (v : ℕ) (hv : v ≤ i) :
        ‖PowerSeries.coeff v (F.genus (d.length+1+2*b))‖ ≤
        (S+(l : ℝ)+1)^(2*v)*PowerSeries.coeff v g := by
      have hbr := Finset.mem_range.mp hb
      exact (hgenus v (by dsimp [r] at *; omega) _ (by omega)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (by unfold scalarOrderWeight; positivity)
          (hscalar _ (by omega) (by dsimp [r]; omega) v hv) _) (hg v))
    have hpoint (v : ℕ) (hv : v ∈ Finset.range (t+l-1)) :
        ‖PowerSeries.coeff i (a*(C (ComplexCanonical.smallW P kernelReferenceRoot z u (v::WP.HigherOrder.selectedNat d I))*
          complexityShift (r : ℂ) (F.profile ((t+l-2-v)::WP.HigherOrder.selectedNat d ((Finset.range d.length)\I)))))‖ ≤
        B*(S+(l : ℝ)+1)^(2*i)*PowerSeries.coeff i Q := by
      have hpr (w : ℕ) (hw : w ≤ i) :
          ‖PowerSeries.coeff w (F.profile ((t+l-2-v)::WP.HigherOrder.selectedNat d ((Finset.range d.length)\I)))‖ ≤
          (S+(l : ℝ)+1)^(2*w)*PowerSeries.coeff w e := by
        have hwt := separating_order_weight (M : ℝ) hM0 w K t l v d ((Finset.range d.length)\I)
          (by omega) (Finset.mem_range.mp hv)
        have hwt' : profileOrderWeight (M : ℝ) w
            ((t+l-2-v)::WP.HigherOrder.selectedNat d ((Finset.range d.length)\I)) ≤ S+(l : ℝ)+1 := by
          dsimp only [S]
          linarith
        exact (hprofile w (by dsimp [r] at *; omega) _ (by simp)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (by unfold profileOrderWeight; positivity) hwt' _) (he w))
      have hb := actual_ratioCore_child_polynomial_weight F (d.length+1) u I.card i K
        (S+(l : ℝ)+1) (by omega) (by omega) hSl c g e _ hc hg he hcu hge hpr
      have halg : a*(C (ComplexCanonical.smallW P kernelReferenceRoot z u (v::WP.HigherOrder.selectedNat d I))*
          complexityShift (r : ℂ) (F.profile ((t+l-2-v)::WP.HigherOrder.selectedNat d ((Finset.range d.length)\I)))) =
        C (ComplexCanonical.smallW P kernelReferenceRoot z u (v::WP.HigherOrder.selectedNat d I))*
          (a*complexityShift (r : ℂ) (F.profile ((t+l-2-v)::WP.HigherOrder.selectedNat d ((Finset.range d.length)\I)))) := by ring
      rw [halg, PowerSeries.coeff_C_mul, norm_mul]
      exact (mul_le_mul (hsmall v) hb (norm_nonneg _) hB).trans_eq (by dsimp [Q]; ring)
    simp only [f, Finset.mul_sum, map_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ v ∈ Finset.range (t+l-1), B*(S+(l : ℝ)+1)^(2*i)*PowerSeries.coeff i Q := Finset.sum_le_sum hpoint
      _ = ((t+l-1 : ℕ) : ℝ)*(B*(S+(l : ℝ)+1)^(2*i)*PowerSeries.coeff i Q) := by simp
      _ ≤ (S+(l : ℝ)+1)*(B*(S+(l : ℝ)+1)^(2*i)*PowerSeries.coeff i Q) :=
        mul_le_mul_of_nonneg_right
          ((pair_count_le_order_weight (M : ℝ) hM0 K t l d).trans (by dsimp [S]; linarith))
          (mul_nonneg (mul_nonneg hB (pow_nonneg hSl0 _)) (hQ i))
      _ = _ := by dsimp [Bs]; rw [pow_succ]; ring
  have hop := source_weighted_unit_sum_bound Ω M C1 hmom z hz K n 1 (by omega)
    S hS1 hMj a ha f Bs hBs hf
  have hser : ComplexCanonical.ratioSeries kernelReferenceRoot z F (d.length+1) u I.card *
      ComplexCanonical.coefficientSum (fun l => C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*f l) =
      C ((kernelA kernelReferenceRoot z)^r)*(PowerSeries.X^r*(a*ComplexCanonical.coefficientSum
        (fun l => C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*f l))) := by
    dsimp [ComplexCanonical.ratioSeries, a, ComplexCanonical.ratioCoreSeries, r]
    rw [mul_pow, ← map_pow]
    ring
  change ‖PowerSeries.coeff (n+r) (ComplexCanonical.ratioSeries kernelReferenceRoot z F (d.length+1) u I.card *
    ComplexCanonical.coefficientSum (fun l => C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*f l))‖ ≤ _
  rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, norm_mul, norm_pow]
  have hh := mul_le_mul_of_nonneg_left hop (pow_nonneg (norm_nonneg (kernelA kernelReferenceRoot z)) r)
  exact hh.trans_eq (by dsimp [Bs, Q, S, r]; ring)

end WP.V5.PolynomialCertificate.Completion
