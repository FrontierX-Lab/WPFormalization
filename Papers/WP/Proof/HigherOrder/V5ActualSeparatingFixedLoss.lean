import Papers.WP.Proof.HigherOrder.V5SeparatingCompoundAtom
import Papers.WP.Proof.HigherOrder.V5SeparatingKernelLabels
import Papers.WP.Proof.HigherOrder.SeparatingRemainderStep

/-! The true retained separating atom, summed over its actual labels,
bounded-component node and infinite kernel. Only strict previous-order
four-stage errors enter. Constants precede all topology and order data. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

lemma actual_separating_fixed_loss_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ C D B M₀ : ℝ, 0 < C ∧ 0 < D ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ a : ℝ, 0 < a → a ≤ A → ∀ L : ℕ, 2 ≤ L →
      ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4,
        ExponentialRemainderStage P M A σ₁ st q (E q)) →
      ∀ g t : ℕ, ∀ d : List ℕ, Stable g (d.length + 1) → 1 ≤ complexity g (d.length + 1) →
      exponentialOrderScale M a (d.length + 1) L / (complexity g (d.length + 1) : ℝ) < 1 / 2 →
      ∀ Y ∈ Icc (0 : ℝ) y₀, ∀ j s : ℕ, s ≤ d.length → Stable j (s + 1) →
      2 ≤ 2 * j + s → 2 * j + s < L →
      |separatingCardinalityRemainder P g t L d Y j s| ≤
        C * D ^ (2 * j + s) * exponentialOrderScale M a (d.length + 1) L ^ L /
          (complexity g (d.length + 1) : ℝ) ^ L * Real.exp ((σ₁ + a) * (t :: d).sum) *
          ((∑ i ∈ Finset.range (L - (2 * j + s)), B ^ i * E (L - (2 * j + s) - i)) + B ^ (L - (2 * j + s))) := by
  have hσ₁ : 0 < σ₁ := hσ₀.trans_le hσσ
  obtain ⟨Cc, Bc, Mc, hCc, hBc, hMc, hprof, hscalar⟩ := selected_actual_coefficients_ge_one P σ₀ hσ₀ (by linarith)
  obtain ⟨K, hK, hcompound⟩ := actual_large_component_profile_single_weight P Cc Bc Mc σ₀ hCc hBc hMc hσ₀ hprof hscalar
  obtain ⟨T, hT, hsmallW⟩ := smallW_real_uniform_complexity_bound P
  obtain ⟨Kw, _A₀, hρ, hKw, _hA₀, hweight, _hAabs⟩ := selected_actual_kernel_geometric_bounds
  have hρ0 : 0 < mergerKernelRadius := by linarith
  have hexpgap : Real.exp (σ₁ + A) < mergerKernelRadius := by
    calc
      _ < Real.exp (Real.log mergerKernelRadius) := Real.exp_lt_exp.mpr hgap
      _ = _ := Real.exp_log hρ0
  obtain ⟨Cw, hCw, hmoment⟩ := exponential_geometric_moment hρ0 hexpgap hKw 0
  let M₀ : ℝ := max 2 (max (2 * A) (Mc * A))
  refine ⟨Cw, 3 * T * K, 8 * Bc, M₀, hCw, by positivity, by linarith, le_max_left _ _, ?_⟩
  intro M hM a ha haA L hL E hE hprev g t d _hstable hh hsmall Y hY j s hs hjs hr2 hrL
  have hAM : 2 * A ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hMcM : Mc * A ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM0 : 0 ≤ M := by linarith
  have haM : a ≤ M := by linarith
  let p := d.length + 1
  let r := 2 * j + s
  let Z := exponentialOrderScale M a p L
  let h : ℝ := complexity g p
  let β := σ₁ + a
  let Q := (∑ i ∈ Finset.range (L - r), (8 * Bc) ^ i * E (L - r - i)) + (8 * Bc) ^ (L - r)
  let F := K ^ r * Z ^ (L - r) / h ^ L * Q
  let R : Finset ℕ → ℕ → ℕ → ℝ := fun I l u =>
    (W P (g - j) (p - s) Y / W P g p Y) *
      profile P (g - j) ((t + l - 2 - u) :: selectedNat d ((Finset.range d.length) \ I)) Y -
      truncationValue (ratioSeries Y (formalHierarchyJet P Y) p j s *
        complexityShift (r : ℝ) (formalProfile P Y ((t + l - 2 - u) :: selectedNat d ((Finset.range d.length) \ I)))) L (1 / h)
  have hh0 : 0 < h := by dsimp [h, p]; exact_mod_cast (show 0 < complexity g (d.length + 1) by omega)
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0 ha _ _
  have hZL : (L : ℝ) ≤ Z := order_le_exponentialOrderScale ha haM
  have hZpr : (p : ℝ) + (r : ℝ) ≤ Z := by
    have hb : 2 * (L : ℝ) ≤ M * L / a := (le_div_iff₀ ha).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right (show 2 * a ≤ M by linarith) (Nat.cast_nonneg (α := ℝ) L)])
    have hr : (r : ℝ) ≤ L := by exact_mod_cast (show r ≤ L by dsimp [r]; omega)
    dsimp [Z, exponentialOrderScale]
    linarith
  have hg := linear_weight_parent_genus_large g p L M A a hAM ha haA hh hsmall
  obtain ⟨hjg, hlarge⟩ := low_loss_split_child_valid_of_genus g p j s L hg hrL.le (by dsimp [p]; omega)
  have hlin : 2 * (r : ℝ) ≤ h := by
    have hr : (r : ℝ) ≤ L := by exact_mod_cast (show r ≤ L by dsimp [r]; omega)
    have hz : Z < h / 2 := by
      have ht := (div_lt_iff₀ hh0).mp hsmall
      change Z < 1 / 2 * h at ht
      linarith
    linarith
  have hLh : (L : ℝ) / h ≤ 1 := ((div_le_div_of_nonneg_right hZL hh0.le).trans hsmall.le).trans (by norm_num)
  have hQ : 0 ≤ Q := add_nonneg (Finset.sum_nonneg (fun i hi => mul_nonneg (by positivity) (hE _))) (by positivity)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hpoint (I : Finset ℕ) (hI : I ∈ Finset.powersetCard s (Finset.range d.length)) (l u : ℕ) (_hu : u < t + l - 1) :
      |R I l u| ≤ F * Real.exp (β * ((t :: d).sum + l)) := by
    obtain ⟨hIs, hcard⟩ := Finset.mem_powersetCard.mp hI
    have hlen : ((t + l - 2 - u) :: selectedNat d ((Finset.range d.length) \ I)).length = p - s := by
      rw [List.length_cons, selectedNat_cardinality_length d _ Finset.sdiff_subset,
        Finset.card_sdiff_of_subset hIs, Finset.card_range, hcard]
      dsimp [p]
      omega
    have hb := hcompound M A σ₁ a hA hAM hMcM hσσ ha haA g p j s L hjg (by dsimp [p]; omega)
      hlarge hr2 hrL _ hlen Y hY hlin hLh E hE hprev
    have hsum : ((t + l - 2 - u) :: selectedNat d ((Finset.range d.length) \ I)).sum ≤ (t :: d).sum + l := by
      have ht := selectedNat_sum_le d ((Finset.range d.length) \ I)
      simp only [List.sum_cons]
      omega
    have he : Real.exp (β * (((t + l - 2 - u) :: selectedNat d ((Finset.range d.length) \ I)).sum : ℝ)) ≤
        Real.exp (β * ((t :: d).sum + l)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) (by dsimp [β]; linarith))
    have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ K ^ r * Z ^ (L - r) / h ^ L * Q by positivity)
    exact hb.trans ((by convert he' using 1; dsimp [R, F, Q, Z, h, β, r]; ring))
  have hm := hmoment (fun l => (weight Y l : ℂ)) (by
    intro l
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hweight Y hY l) β (by dsimp [β]; linarith)
  have hwm : Summable (fun l : ℕ => |weight Y l| * Real.exp (β * l)) := by
    simpa only [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] using hm.1
  have hws : (∑' l : ℕ, |weight Y l| * Real.exp (β * l)) ≤ Cw := by
    simpa only [pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] using hm.2
  have hb := (actual_separating_cardinality_exponential_kernel_bound P T hT hsmallW j s t d hjs hr2 Z F β Cw Y
    (by simpa only [p, r, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hZpr) hF hCw.le hY hwm hws R hpoint).2
  have heq : (∑' l : ℕ, weight Y l * (∑ I ∈ Finset.powersetCard s (Finset.range d.length),
      ∑ u ∈ Finset.range (t + l - 1), smallW P Y j (u :: selectedNat d I) * R I l u)) =
        separatingCardinalityRemainder P g t L d Y j s := by
    apply tsum_congr
    intro l
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    rw [separating_atom_remainder_identity]
    have hc := (Finset.mem_powersetCard.mp hI).2
    simp only [hc]
    rfl
  rw [heq] at hb
  apply hb.trans_eq
  have hpow : Z ^ r * Z ^ (L - r) = Z ^ L := by rw [← pow_add, Nat.add_sub_of_le hrL.le]
  calc
    _ = Cw * (3 * T * K) ^ r * (Z ^ r * Z ^ (L - r)) / h ^ L * Real.exp (β * (t :: d).sum) * Q := by
      dsimp [F]
      rw [mul_pow, mul_pow, mul_pow, mul_pow]
      ring
    _ = _ := by rw [hpow]

#print axioms actual_separating_fixed_loss_exponential_row
end WP.HigherOrder.V5
