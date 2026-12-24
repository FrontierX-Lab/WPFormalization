import Papers.WP.Proof.Local.SourceRootFunctional.SublinearFixedPattern
import Papers.WP.Proof.Local.SourceRootFunctional.SublinearTailUnfiltered

/-! The fixed-carrier estimate (S.12) on the full WP label sum of a stratum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace WP.V5.RootFunctional

open Finset Filter WP.External WP.V5.Stage1.CriticalMovingNumerics WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation
open scoped Asymptotics BigOperators Classical Topology

universe u v

/-- Use the full-convolution branch of (S.11) at threshold one, which keeps
every feasible label allocation. The constant depends on the fixed carrier
complexity, and the same sum satisfies all three scales in (S.12). -/
theorem sublinear_fixed_carrier_stratum_bound :
    ∃ (C : ℝ) (n₀ A : ℕ), 4 ≤ C ∧ 2 ≤ n₀ ∧ 1 ≤ A ∧
    ∀ (g n h a k sigma b w B K Δ d : ℕ) (s : Finset (Fin b → ℕ))
      (degree : Fin b → ℕ) (e : Fin w ↪ Fin b)
      (data : s → ComplementaryAllocation) (hblocks : ∀ i, (data i).blocks = b)
      (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P),
      let m := 2 * h + a + k - 2
      let Cₘ := ((A * (1 + m) : ℕ) : ℝ) ^ (A * (1 + m))
      1 ≤ m → n₀ ≤ n → C * ((n + (1 + m) ^ 2 : ℕ) : ℝ) ≤ g →
      (∀ i (j : Fin b), (data i).genus (Fin.cast (hblocks i).symm j) = i.val j) →
      (∀ i (j : Fin b), (data i).degree (Fin.cast (hblocks i).symm j) = degree j) →
      (∀ i, univ.map (e.trans (Fin.castOrderIso (hblocks i).symm).toEquiv.toEmbedding) =
        (data i).stableVertices) →
      (∀ i, ((data i).g, (data i).n, (data i).carrierGenus, (data i).carrierCusps,
          (data i).slots, (data i).selfPairs, (data i).blocks) = (g, n, h, a, k, sigma, b)) →
      (∀ i, a + outsideForcedCusps (data i) = B) →
      (∀ i, (data i).K.toNat = K ∧ (data i).deltaTopology.toNat = Δ ∧
        (data i).baseDeficit.toNat = d) →
      (∑ i ∈ s.attach, sublinearTailWeight (data i) P G 0) ≤
        Cₘ * ((n : ℝ) ^ B / (g : ℝ) ^ d) ∧
      (∑ i ∈ s.attach, sublinearTailWeight (data i) P G 0) ≤
        Cₘ * ((g : ℝ) * ((n : ℝ) / g) ^ (m + b)) ∧
      (∑ i ∈ s.attach, sublinearTailWeight (data i) P G 0) ≤
        Cₘ * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1)) := by
  obtain ⟨C, n₀, A, hC, hn₀, hA, hStratum⟩ := sublinear_fixed_stratum_bound
  refine ⟨C, n₀, A, hC, hn₀, hA, ?_⟩
  intro g n h a k sigma b w B K Δ d s degree e data hblocks P G
  dsimp only
  intro hm hn hgen hgenus hdegree hstable hCommon hB hIndices
  let m := 2 * h + a + k - 2
  let Cₘ := ((A * (1 + m) : ℕ) : ℝ) ^ (A * (1 + m))
  let W := ∑ i ∈ s.attach, sublinearTailWeight (data i) P G 0
  change W ≤ Cₘ * ((n : ℝ) ^ B / (g : ℝ) ^ d) ∧
    W ≤ Cₘ * ((g : ℝ) * ((n : ℝ) / g) ^ (m + b)) ∧
    W ≤ Cₘ * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1))
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    let i : s := ⟨v, hv⟩
    let D := data i
    obtain ⟨hgD, _, hhD, haD, hkD, _, hbD⟩ : D.g = g ∧ D.n = n ∧
        D.carrierGenus = h ∧ D.carrierCusps = a ∧ D.slots = k ∧ D.selfPairs = sigma ∧
        D.blocks = b := by
      simpa only [D, Prod.mk.injEq] using hCommon i
    have hmD : D.carrierComplexity.toNat = m := by
      unfold carrierComplexity m
      rw [hhD, haD, hkD]
      omega
    have hBD : D.baseCusps.toNat = B := by
      have hsum : D.baseCusps = (D.carrierCusps : ℤ) + outsideForcedCusps D := by
        unfold baseCusps outsideForcedCusps
        push_cast
        ring
      rw [hsum, haD]
      exact_mod_cast hB i
    have hwD : D.stableVertices.card = w := by
      rw [← hstable i, card_map, card_univ, Fintype.card_fin]
    obtain ⟨hKD, hΔD, hdD⟩ := hIndices i
    change D.K.toNat = K at hKD
    change D.deltaTopology.toNat = Δ at hΔD
    change D.baseDeficit.toNat = d at hdD
    obtain ⟨_, hw, hwb, _, hindex, _, hd, _⟩ :
        1 ≤ m ∧ 1 ≤ w ∧ w ≤ b ∧ b ≤ m + 2 ∧ Δ + B = m + b ∧
          K + Δ = 2 * g - 2 ∧ d + 1 = m + b ∧ B ≤ d + 1 := by
      simpa only [hmD, hwD, hbD, hΔD, hBD, hKD, hgD, hdD]
        using complementary_pattern_indices D
    have hb := hw.trans hwb
    have hd₁ : 1 ≤ d := by omega
    have hn₁ : (1 : ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n by omega)
    have hng : (n : ℝ) ≤ g := calc
      _ ≤ (↑(n + (1 + m) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right ..)
      _ = 1 * (↑(n + (1 + m) ^ 2 : ℕ) : ℝ) := (one_mul _).symm
      _ ≤ C * (↑(n + (1 + m) ^ 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := hgen
    have hScale := sublinear_fixed_carrier_scale (n : ℝ) (g : ℝ) B Δ d m b
      hn₁ hng hm hb hindex hd
    have hFirst : W ≤ Cₘ * ((n : ℝ) ^ B / (g : ℝ) ^ d) := by
      have hFull := (hStratum g n h a k sigma b w B K Δ d 1 s degree e data hblocks P G
        le_rfl hm hn hgen hgenus hdegree hstable hCommon hB hIndices).1 hd₁
      simpa only [W, Cₘ, m, sublinearTailWeight_one_eq_zero] using hFull
    have hCₘ : 0 ≤ Cₘ := by dsimp [Cₘ]; positivity
    have hSecond := hFirst.trans (mul_le_mul_of_nonneg_left hScale.1 hCₘ)
    exact ⟨hFirst, hSecond, hSecond.trans (mul_le_mul_of_nonneg_left hScale.2 hCₘ)⟩
  · have hEmpty : s.attach = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i _ => hs ⟨i.1, i.2⟩
    have hzero : W = 0 := by simp [W, hEmpty]
    rw [hzero]
    exact ⟨by dsimp [Cₘ]; positivity, by dsimp [Cₘ]; positivity, by dsimp [Cₘ]; positivity⟩

/-- The deterministic asymptotic consequence of a fixed-carrier upper bound
with the last scale in (S.12). -/
theorem sublinear_fixed_carrier_isLittleO_of_bound {ι : Type*} {l : Filter ι}
    (g n : ι → ℕ) (m : ℕ) (hm : 2 ≤ m) (W : ι → ℝ) (C : ℝ)
    (hDensity : Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (𝓝 0))
    (hW : ∀ᶠ i in l, 0 ≤ W i ∧
      W i ≤ C * (((n i : ℝ) ^ 2 / (g i : ℝ)) * ((n i : ℝ) / (g i : ℝ)) ^ (m - 1))) :
    W =o[l] (fun i => (n i : ℝ) ^ 2 / (g i : ℝ)) := by
  let scale (i : ι) := ((n i : ℝ) ^ 2 / (g i : ℝ)) * ((n i : ℝ) / (g i : ℝ)) ^ (m - 1)
  have hBigO : W =O[l] scale := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hW] with i hi
    rw [Real.norm_of_nonneg hi.1, Real.norm_of_nonneg (show 0 ≤ scale i by dsimp [scale]; positivity)]
    exact hi.2
  exact hBigO.trans_isLittleO (sublinear_fixed_carrier_scale_isLittleO g n m hm hDensity)


/-- The full unfiltered fixed-pattern WP sum has the (S.12) microscopic
scale. Every stable stratum is included in the same fixed-pattern bound. -/
theorem sublinear_fixed_carrier_pattern_bound :
    ∃ (C : ℝ) (n₀ A : ℕ), 4 ≤ C ∧ 2 ≤ n₀ ∧ 1 ≤ A ∧
    ∀ (g n h a k sigma b : ℕ) (s : Finset (Fin b → ℕ))
      (degree : Fin b → ℕ) (data : s → ComplementaryAllocation)
      (hblocks : ∀ i, (data i).blocks = b) (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P),
      let m := 2 * h + a + k - 2
      let Cₘ := ((A * (m + m) : ℕ) : ℝ) ^ (A * (m + m))
      1 ≤ m → n₀ ≤ n → C * ((n + (m + m) ^ 2 : ℕ) : ℝ) ≤ g →
      (∀ i (j : Fin b), (data i).genus (Fin.cast (hblocks i).symm j) = i.val j) →
      (∀ i (j : Fin b), (data i).degree (Fin.cast (hblocks i).symm j) = degree j) →
      (∀ i, ((data i).g, (data i).n, (data i).carrierGenus, (data i).carrierCusps,
          (data i).slots, (data i).selfPairs) = (g, n, h, a, k, sigma)) →
      (∑ i ∈ s.attach, sublinearTailWeight (data i) P G 0) ≤
        Cₘ * (((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1)) := by
  obtain ⟨C, n₀, A, hC, hn₀, hA, hPattern⟩ := sublinear_fixed_pattern_bound
  refine ⟨C, n₀, A, hC, hn₀, hA, ?_⟩
  intro g n h a k sigma b s degree data hblocks P G
  dsimp only
  intro hm hn hgen hgenus hdegree hCommon
  let m := 2 * h + a + k - 2
  have hWeight (i : s) : sublinearTailWeight (data i) P G m = sublinearTailWeight (data i) P G 0 := by
    let D := data i
    obtain ⟨_, _, hhD, haD, hkD, _⟩ : D.g = g ∧ D.n = n ∧ D.carrierGenus = h ∧
        D.carrierCusps = a ∧ D.slots = k ∧ D.selfPairs = sigma := by
      simpa only [D, Prod.mk.injEq] using hCommon i
    have hIndex : (m : ℤ) = D.carrierComplexity := by
      have hStable := D.carrier_stable
      unfold carrierComplexity
      rw [hhD, haD, hkD]
      dsimp [m]
      omega
    have hmD : (m : ℤ) ≤ D.baseDeficit := by
      rw [hIndex]
      have hp := D.root.isLt
      unfold baseDeficit
      omega
    rw [sublinearTailWeight_of_le_baseDeficit D P G m hmD, sublinearTailWeight_zero]
  have hProof := hPattern g n h a k sigma b m s degree data hblocks P G
    hm hm hn hgen hgenus hdegree hCommon
  have hEq : ((n : ℝ) ^ 2 / g) * ((n : ℝ) / g) ^ (m - 1) =
      (n : ℝ) ^ (m + 1) / (g : ℝ) ^ m := calc
    _ = (n : ℝ) ^ 2 * (n : ℝ) ^ (m - 1) / ((g : ℝ) * (g : ℝ) ^ (m - 1)) := by
      rw [div_pow, div_mul_div_comm]
    _ = (n : ℝ) ^ (2 + (m - 1)) / (g : ℝ) ^ (1 + (m - 1)) := by
      rw [pow_add, pow_add, pow_one]
    _ = _ := by rw [show 2 + (m - 1) = m + 1 by omega, show 1 + (m - 1) = m by omega]
  simpa only [hWeight, ← hEq] using hProof

end WP.V5.RootFunctional
