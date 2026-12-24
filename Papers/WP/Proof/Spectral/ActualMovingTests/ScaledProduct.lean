import Papers.WP.Proof.Spectral.ActualMovingTests.ScaledComposition
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ScaledComposition
open Set Filter
open scoped Topology

/-- A fixed smooth factor costs a scale-independent constant. All its compact
jets are PRODUCED from smoothness, and the exact scale exponent remains R. -/
lemma scaled_product_jets (J φ w : ℝ → ℝ) (s K : Set ℝ)
    (hJ : ContDiffOn ℝ (⊤:ℕ∞) J s) (hw : ContDiffOn ℝ (⊤:ℕ∞) w s)
    (hs : UniqueDiffOn ℝ s) (hK : IsCompact K) (hKs : K⊆s)
    (hJpos : MapsTo J s (Ici 0))
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) (R : ℕ) :
    ∃ M : ℝ, 0<M ∧ ∀ lmb : ℝ, 1≤lmb → ∀ n≤R, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ n (fun y => φ (lmb*J y)*w y) s x‖≤M*lmb^R := by
  obtain ⟨C,hC,hcomp⟩ := scaled_composition_jets J φ s K hJ hs hK hKs hJpos hφ htail R
  obtain ⟨B,hB,hwB⟩ := compact_jets_bounded w s K hw hs hK hKs R
  let M : ℝ := 2^R*C*B
  refine ⟨M,by dsimp [M];positivity,?_⟩
  intro lmb hlmb n hn x hx
  have hlmb0 : 0≤lmb := zero_le_one.trans hlmb
  have hmap : MapsTo (fun y => lmb*J y) s (Ici 0) :=
    fun y hy => mul_nonneg hlmb0 (hJpos hy)
  have hsm : ContDiffOn ℝ (⊤:ℕ∞) (fun y => φ (lmb*J y)) s :=
    hφ.comp (contDiffOn_const.mul hJ) hmap
  have hmul := norm_iteratedFDerivWithin_mul_le hsm hw hs (hKs hx)
    (by simp : (n:WithTop ℕ∞)≤(↑(⊤:ℕ∞):WithTop ℕ∞))
  apply hmul.trans
  calc
    (∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*
        ‖iteratedFDerivWithin ℝ i (fun y => φ (lmb*J y)) s x‖*
        ‖iteratedFDerivWithin ℝ (n-i) w s x‖) ≤
      ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)*(C*lmb^R)*B := by
        apply Finset.sum_le_sum
        intro i hi
        have hiR : i≤R := (Finset.mem_range_succ_iff.mp hi).trans hn
        gcongr
        · exact hcomp lmb hlmb i hiR x hx
        · exact hwB (n-i) (by omega) x hx
    _ = (2:ℝ)^n*C*B*lmb^R := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      ring
    _ ≤ M*lmb^R := by
      dsimp [M]
      gcongr
      norm_num

/-- The positive source interval permits the actual multiplier 1/x, with
no denominator loss in c. Both original phi-tail alternatives are retained. -/
lemma scaled_quotient_c_jets (J φ : ℝ → ℝ) (a : ℝ)
    (hJ : ContDiffOn ℝ (⊤:ℕ∞) J (Ici 1))
    (hJpos : MapsTo J (Ici 1) (Ici 0))
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) (R : ℕ) :
    ∃ M : ℝ, 0<M ∧ ∀ c ∈ Ioc (0:ℝ) 1, ∀ n≤R, ∀ x ∈ Icc 1 a,
      |iteratedDerivWithin n (fun y => φ (J y/c^2)/y) (Ici 1) x|≤M/c^(2*R) := by
  have hw : ContDiffOn ℝ (⊤:ℕ∞) (fun y : ℝ => y⁻¹) (Ici 1) :=
    contDiffOn_id.inv (fun y hy => ne_of_gt (lt_of_lt_of_le zero_lt_one hy))
  obtain ⟨M,hM,hbound⟩ := scaled_product_jets J φ (fun y => y⁻¹) (Ici 1) (Icc 1 a)
    hJ hw (uniqueDiffOn_Ici 1) isCompact_Icc (fun y hy => hy.1) hJpos hφ htail R
  refine ⟨M,hM,?_⟩
  intro c hc n hn x hx
  have hc2 : c^2≤1 := by nlinarith [hc.1,hc.2]
  have hlmb : 1≤(c^2)⁻¹ := by
    rw [← one_div]
    exact (one_le_div (sq_pos_of_pos hc.1)).mpr (by simpa using hc2)
  have hb := hbound ((c^2)⁻¹) hlmb n hn x hx
  simpa only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,Real.norm_eq_abs,
    div_eq_mul_inv,mul_comm ((c^2)⁻¹),inv_pow,← pow_mul] using hb

#print axioms scaled_product_jets
#print axioms scaled_quotient_c_jets
end WP.V5.Spectral.ScaledComposition
