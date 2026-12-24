import Papers.WP.Proof.HigherOrder.V5SeparatingLinearGeometry
import Papers.WP.Proof.HigherOrder.SmallComponentBounds
import Papers.WP.Proof.HigherOrder.V5GevreySeparatingCount

/-! The actual bounded component has loss-controlled support. Its Gamma
amplitude, actual labels and true kernel spend r weights, with no parent
profile-degree count. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma real_bounded_component_node_zero (P : PsiTheory) (Y : ℝ)
    (j s r u : ℕ) (d : List ℕ) (hr : 2 * j + s = r) (hd : d.length = s) (hu : 2 * r < u) :
    smallW P Y j (u :: d) = 0 := by
  have hdim : dimension j (u :: d).length < (u :: d).sum := by
    simp only [List.length_cons, List.sum_cons, hd]
    have ht := bounded_component_dimension_le j s r hr
    omega
  unfold smallW
  rw [normalized_excess P j (u :: d) Y hdim, mul_zero]

lemma real_bounded_component_node_abs_sum (P : PsiTheory) (Y : ℝ)
    (j s r N : ℕ) (d : List ℕ) (hr : 2 * j + s = r) (hd : d.length = s)
    (f : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hpoint : ∀ u : ℕ, u < N → u ≤ 2 * r → |smallW P Y j (u :: d) * f u| ≤ C) :
    |∑ u ∈ Finset.range N, smallW P Y j (u :: d) * f u| ≤ (2 * (r : ℝ) + 1) * C := by
  classical
  let S := (Finset.range N).filter (fun u => u ≤ 2 * r)
  have he : (∑ u ∈ Finset.range N, smallW P Y j (u :: d) * f u) =
      ∑ u ∈ S, smallW P Y j (u :: d) * f u := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro u hu hnot
    have hur : 2 * r < u := by simpa only [S, Finset.mem_filter, hu, true_and, not_le] using hnot
    rw [real_bounded_component_node_zero P Y j s r u d hr hd hur, zero_mul]
  have hsub : S ⊆ Finset.range (2 * r + 1) := by
    intro u hu
    exact Finset.mem_range.mpr (by have ht := (Finset.mem_filter.mp hu).2; omega)
  have hcard : (S.card : ℝ) ≤ 2 * (r : ℝ) + 1 := by
    have ht := Finset.card_le_card hsub
    rw [Finset.card_range] at ht
    exact_mod_cast ht
  rw [he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun u hu =>
    hpoint u (Finset.mem_range.mp (Finset.mem_filter.mp hu).1) (Finset.mem_filter.mp hu).2)).trans
    ((by simp only [Finset.sum_const, nsmul_eq_mul] : (∑ _u ∈ S, C) = (S.card : ℝ) * C).le.trans
      (mul_le_mul_of_nonneg_right hcard hC)))

lemma actual_separating_cardinality_exponential_kernel_bound
    (P : PsiTheory) (T : ℝ) (hT : 1 ≤ T)
    (hsmall : ∀ j : ℕ, ∀ d : List ℕ, Stable j d.length → 1 ≤ d.length → ∀ Y ∈ Icc (0 : ℝ) y₀,
      |smallW P Y j d| ≤ Real.Gamma (complexity j d.length : ℝ) * T ^ complexity j d.length)
    (j s t : ℕ) (d : List ℕ) (hstable : Stable j (s + 1)) (hr : 2 ≤ 2 * j + s)
    (Z F β Cw Y : ℝ) (hZ : ((d.length + 1 : ℕ) : ℝ) + (2 * j + s) ≤ Z) (hF : 0 ≤ F) (_hCw : 0 ≤ Cw)
    (hY : Y ∈ Icc (0 : ℝ) y₀)
    (hwmom : Summable (fun l : ℕ => |weight Y l| * Real.exp (β * l)))
    (hwsum : (∑' l : ℕ, |weight Y l| * Real.exp (β * l)) ≤ Cw)
    (R : Finset ℕ → ℕ → ℕ → ℝ)
    (hR : ∀ I ∈ Finset.powersetCard s (Finset.range d.length), ∀ l u : ℕ, u < t + l - 1 →
      |R I l u| ≤ F * Real.exp (β * ((t :: d).sum + l))) :
    Summable (fun l : ℕ => weight Y l * (∑ I ∈ Finset.powersetCard s (Finset.range d.length),
      ∑ u ∈ Finset.range (t + l - 1), smallW P Y j (u :: selectedNat d I) * R I l u)) ∧
    |∑' l : ℕ, weight Y l * (∑ I ∈ Finset.powersetCard s (Finset.range d.length),
      ∑ u ∈ Finset.range (t + l - 1), smallW P Y j (u :: selectedNat d I) * R I l u)| ≤
      Cw * (3 * T * Z) ^ (2 * j + s) * F * Real.exp (β * (t :: d).sum) := by
  let r := 2 * j + s
  let G := Real.Gamma ((r - 1 : ℕ) : ℝ) * T ^ (r - 1)
  let W := fun l : ℕ => ∑ I ∈ Finset.powersetCard s (Finset.range d.length),
    ∑ u ∈ Finset.range (t + l - 1), smallW P Y j (u :: selectedNat d I) * R I l u
  have hT0 : 0 ≤ T := by linarith
  have hG : 0 ≤ G := by
    have hΓ : 0 < Real.Gamma ((r - 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos (by exact_mod_cast (show 0 < r - 1 by dsimp [r]; omega))
    dsimp [G]
    positivity
  have hZ0 : 0 ≤ Z := (show 0 ≤ ((d.length + 1 : ℕ) : ℝ) + (2 * j + s) by positivity).trans hZ
  have hbudget := separating_label_scale_budget (d.length + 1) r s hr (by dsimp [r]; omega) T Z hT (by simpa only [r, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hZ)
  simp only [Nat.add_sub_cancel] at hbudget
  have hpoint (l : ℕ) : |W l| ≤ ((3 * T * Z) ^ r * F) * Real.exp (β * ((t :: d).sum + l)) := by
    have hnode (I : Finset ℕ) (hI : I ∈ Finset.powersetCard s (Finset.range d.length)) :
        |∑ u ∈ Finset.range (t + l - 1), smallW P Y j (u :: selectedNat d I) * R I l u| ≤
          (2 * (r : ℝ) + 1) * (G * F * Real.exp (β * ((t :: d).sum + l))) := by
      obtain ⟨hIs, hcard⟩ := Finset.mem_powersetCard.mp hI
      have hlen : (selectedNat d I).length = s := (ComplexCanonical.selectedNat_length_eq_card d I hIs).trans hcard
      apply real_bounded_component_node_abs_sum P Y j s r (t + l - 1) (selectedNat d I) rfl hlen (R I l) (by positivity)
      intro u hu _hur
      have hc : complexity j (u :: selectedNat d I).length = r - 1 := by
        simp only [List.length_cons, hlen]
        dsimp [r]
        unfold complexity Stable at *
        omega
      have hb := hsmall j (u :: selectedNat d I) (by simpa only [List.length_cons, hlen] using hstable) (by simp only [List.length_cons]; omega) Y hY
      rw [hc] at hb
      rw [abs_mul]
      simpa only [G, List.sum_cons, Nat.cast_add, mul_assoc] using (mul_le_mul hb (hR I hI l u hu) (abs_nonneg _) hG)
    have hb := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hnode)
    change |W l| ≤ _ at hb
    apply hb.trans
    have ht := mul_le_mul_of_nonneg_right hbudget (show 0 ≤ F * Real.exp (β * ((t :: d).sum + l)) by positivity)
    convert ht using 1
    · simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_range, nsmul_eq_mul]
      dsimp [G]
      ring
    · ring
  let K := (3 * T * Z) ^ r * F * Real.exp (β * (t :: d).sum)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp (l : ℕ) : |weight Y l * W l| ≤ K * (|weight Y l| * Real.exp (β * l)) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (hpoint l) (abs_nonneg (weight Y l))).trans_eq
    rw [show β * (((t :: d).sum : ℝ) + l) = β * (t :: d).sum + β * l by ring, Real.exp_add]
    dsimp [K]
    ring
  have hn : Summable (fun l : ℕ => |weight Y l * W l|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hp (hwmom.mul_left K)
  have hs : Summable (fun l : ℕ => weight Y l * W l) := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hn)
  refine ⟨hs, ?_⟩
  have hab := norm_tsum_le_tsum_norm hs.norm
  simp only [Real.norm_eq_abs] at hab
  apply hab.trans
  calc
    _ ≤ ∑' l : ℕ, K * (|weight Y l| * Real.exp (β * l)) := hn.tsum_le_tsum hp (hwmom.mul_left K)
    _ = K * (∑' l : ℕ, |weight Y l| * Real.exp (β * l)) := tsum_mul_left
    _ ≤ K * Cw := mul_le_mul_of_nonneg_left hwsum hK
    _ = _ := by dsimp [K, r]; ring

#print axioms real_bounded_component_node_zero
#print axioms real_bounded_component_node_abs_sum
#print axioms actual_separating_cardinality_exponential_kernel_bound
end WP.HigherOrder.V5
