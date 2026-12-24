import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.LinearJoint

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.ComplexCanonical WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem nonseparatingSeries_exact_norm_bound (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (C1 Amax : ℝ) (_hC1 : 0 ≤ C1) (hAmax : 0 ≤ Amax)
    (hmom : PolynomialMomentControl Ω M C1) (z : ℂ) (hz : z ∈ Ω)
    (hA : ‖kernelA kernelReferenceRoot z‖ ≤ Amax) (j : ℕ)
    (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c)
    (hg : ∀ i, 0 ≤ PowerSeries.coeff i g)
    (hc0 : ∀ p, constantCoeff (F.cusp p) = 1) (hg0 : ∀ p, constantCoeff (F.genus p) = 1)
    (hprofile : ∀ i ≤ j, ∀ v : List ℕ, 1 ≤ v.length →
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ profileOrderWeight (M : ℝ) i v^(2*i)*PowerSeries.coeff i e)
    (hcusp : ∀ i ≤ j, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.cusp p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i c)
    (hgenus : ∀ i ≤ j, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.genus p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i g)
    (t : ℕ) (d : List ℕ) :
    ‖PowerSeries.coeff (j+1) (ComplexCanonical.nonseparatingSeries kernelReferenceRoot z F t d)‖ ≤
      2*C1*Amax*profileOrderWeight (M : ℝ) (j+1) (t::d)^(2*j+1)*
        PowerSeries.coeff j ((PowerSeries.exp ℝ)*(c*g*e)) := by
  let S := profileOrderWeight (M : ℝ) (j+1) (t::d)
  let a : PowerSeries ℂ := ((1-C 1*PowerSeries.X : PowerSeries ℂ)⁻¹)*
    complexityShift 1 (F.cusp (d.length+2))*F.genus (d.length+1)
  let f : ℕ → PowerSeries ℂ := fun l => ∑ u ∈ Finset.range (t+l-1),
    complexityShift 1 (F.profile (u::(t+l-2-u)::d))
  let B := fun i => PowerSeries.coeff i ((PowerSeries.exp ℝ)*(c*g*e))
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hS1 : 1 ≤ S := by
    dsimp [S, profileOrderWeight]
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α:=ℝ) t, Nat.cast_nonneg (α:=ℝ) d.sum,
      Nat.cast_nonneg (α:=ℝ) d.length, mul_nonneg hM0 (Nat.cast_nonneg (α:=ℝ) (j+1))]
  have hMj : (M : ℝ)*(j+1) ≤ S := by
    dsimp [S, profileOrderWeight]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α:=ℝ) t, Nat.cast_nonneg (α:=ℝ) d.sum,
      Nat.cast_nonneg (α:=ℝ) d.length]
  have hJS : ((j+1 : ℕ) : ℝ) ≤ S := by
    have h := mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg (α:=ℝ) (j+1))
    push_cast at h ⊢
    nlinarith
  have hbase : scalarOrderWeight (M : ℝ) (j+1) (d.length+1) ≤ S := by
    dsimp [S, scalarOrderWeight, profileOrderWeight]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α:=ℝ) (t::d).sum]
  have hB : ∀ i ≤ j, 0 ≤ B i := fun i hi =>
    coeff_mul_nonneg exp_coeff_nonneg (coeff_mul_nonneg (coeff_mul_nonneg hc hg) he) i
  have ha : constantCoeff a ≠ 0 := by
    simp [a, ComplexCanonical.complexityShift_constant, hc0, hg0]
  have hf (i : ℕ) (hi : i ≤ j) (l : ℕ) :
      ‖PowerSeries.coeff i (a*f l)‖ ≤ B i*(S+(l : ℝ)+1)^(2*i+1) := by
    have hSl : ((j+1 : ℕ) : ℝ) ≤ S+(l : ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) l]
    have hSl0 : 0 ≤ S+(l : ℝ)+1 := (Nat.cast_nonneg (j+1)).trans hSl
    have hscalar (q : ℕ) (hq : 1 ≤ q) (hqmax : q ≤ d.length+2)
        (v : ℕ) (hv : v ≤ i) : scalarOrderWeight (M : ℝ) v q ≤ S+(l : ℝ)+1 := by
      have hsc := scalar_order_weight_shift (M : ℝ) hM1 v (j+1) (d.length+1) q 1
        (by omega) (by omega)
      exact (hsc.trans hbase).trans (by linarith [Nat.cast_nonneg (α:=ℝ) l])
    have hpoint (u : ℕ) (hu : u ∈ Finset.range (t+l-1)) :
        ‖PowerSeries.coeff i (a*complexityShift 1 (F.profile (u::(t+l-2-u)::d)))‖ ≤
        (S+(l : ℝ)+1)^(2*i)*B i := by
      have hpr (v : ℕ) (hv : v ≤ i) :
          ‖PowerSeries.coeff v (F.profile (u::(t+l-2-u)::d))‖ ≤
          (S+(l : ℝ)+1)^(2*v)*PowerSeries.coeff v e := by
        have hw := handle_order_weight (M : ℝ) hM0 v (j+1) t l u d (by omega) (Finset.mem_range.mp hu)
        have hw' : profileOrderWeight (M : ℝ) v (u::(t+l-2-u)::d) ≤ S+(l : ℝ)+1 := by
          simp only [contractionProfile] at hw
          dsimp only [S]
          linarith
        exact (hprofile v (by omega) _ (by simp)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (by unfold profileOrderWeight; positivity) hw' _) (he v))
      have hcu (v : ℕ) (hv : v ≤ i) :
          ‖PowerSeries.coeff v (F.cusp (d.length+2))‖ ≤
          (S+(l : ℝ)+1)^(2*v)*PowerSeries.coeff v c :=
        (hcusp v (by omega) _ (by omega)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by unfold scalarOrderWeight; positivity)
            (hscalar (d.length+2) (by omega) le_rfl v hv) _) (hc v))
      have hge (v : ℕ) (hv : v ≤ i) :
          ‖PowerSeries.coeff v (F.genus (d.length+1))‖ ≤
          (S+(l : ℝ)+1)^(2*v)*PowerSeries.coeff v g :=
        (hgenus v (by omega) _ (by omega)).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by unfold scalarOrderWeight; positivity)
            (hscalar (d.length+1) (by omega) (by omega) v hv) _) (hg v))
      have hb := handle_joint_shift_bound (F.cusp (d.length+2)) (F.genus (d.length+1))
        (F.profile (u::(t+l-2-u)::d)) c g e (S+(l : ℝ)+1) i (j+1)
        (by omega) hSl hc hg he hcu hge hpr
      simpa only [a, B, mul_assoc] using hb
    simp only [f, Finset.mul_sum, map_sum]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ u ∈ Finset.range (t+l-1), (S+(l : ℝ)+1)^(2*i)*B i := Finset.sum_le_sum hpoint
      _ = ((t+l-1 : ℕ) : ℝ)*((S+(l : ℝ)+1)^(2*i)*B i) := by simp
      _ ≤ (S+(l : ℝ)+1)*((S+(l : ℝ)+1)^(2*i)*B i) :=
        mul_le_mul_of_nonneg_right
          ((pair_count_le_order_weight (M : ℝ) hM0 (j+1) t l d).trans (by dsimp [S]; linarith))
          (mul_nonneg (pow_nonneg hSl0 _) (hB i hi))
      _ = _ := by rw [pow_succ]; ring
  have hop := source_weighted_unit_sum_bound Ω M C1 hmom z hz (j+1) j 1 (by omega)
    S hS1 (by exact_mod_cast hMj) a ha f B hB hf
  have hser : ComplexCanonical.nonseparatingSeries kernelReferenceRoot z F t d =
      C (2*kernelA kernelReferenceRoot z)*(PowerSeries.X^1*(a*ComplexCanonical.coefficientSum
        (fun l => C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*f l))) := by
    dsimp [ComplexCanonical.nonseparatingSeries, a, f]
    unfold ComplexCanonical.shiftVariable
    ring
  rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤2)) hop
    (norm_nonneg _) (by positivity : 0≤2*Amax)
  exact hh.trans_eq (by dsimp [S,B]; ring)

end WP.V5.PolynomialCertificate.Completion
