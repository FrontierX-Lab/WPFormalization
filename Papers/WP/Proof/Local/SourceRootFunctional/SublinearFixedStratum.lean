import Papers.WP.Proof.Local.SourceRootFunctional.SublinearSectorEvaluation
import Papers.WP.Proof.Spectral.Scalar.SublinearComplementarySectors
import Papers.WP.Proof.Spectral.Scalar.SublinearSectorPowers

/-! The two deficit sectors of (S.11) for the original WP weights of a
fixed exterior stratum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace WP.V5.RootFunctional

open Finset WP.Analysis WP.External WP.RandomGeometry WP.V5.Stage1.BoundaryGraph
open WP.V5.Stage1.CriticalMovingNumerics WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

universe u v

private def sectorGrade (M t : ℕ) : ℝ := ((M * t : ℕ) : ℝ) ^ (M * t)

private theorem absorb_stratum (L : ℝ) (M : ℕ) (hL : 1 ≤ L) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ t : ℕ, 2 ≤ t →
      16 * (↑t + 1) * (sectorGrade M t * (L ^ (2 * t) * (↑(2 * t : ℕ) : ℝ) * ↑t.factorial))
        ≤ sectorGrade A t := by
  obtain ⟨J, hJ⟩ := exists_nat_ge L
  let A := J + M + 16
  refine ⟨A, by dsimp [A]; omega, ?_⟩
  intro t ht
  let H := ((A * t : ℕ) : ℝ)
  have hH₁ : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ A * t from Nat.mul_pos (by dsimp [A]; omega) (by omega))
  have hle (n : ℕ) (hn : n ≤ A) : (↑(n * t : ℕ) : ℝ) ≤ H := by
    dsimp [H]
    exact_mod_cast Nat.mul_le_mul_right t hn
  have htH : (t : ℝ) ≤ H := by
    simpa only [one_mul] using hle 1 (by dsimp [A]; omega)
  have hLH : L ≤ H := hJ.trans <| by
    have hNat : J ≤ J * t :=
      calc _ = J * 1 := (Nat.mul_one _).symm
           _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    exact (Nat.cast_le.mpr hNat).trans (hle J (by dsimp [A]; omega))
  have hH0 : 0 ≤ H := zero_le_one.trans hH₁
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hpower : H ≤ H ^ t := by
    simpa only [pow_one] using pow_le_pow_right₀ hH₁ (show 1 ≤ t by omega)
  have h16 : (16 : ℝ) ≤ H ^ t := by
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    have h := hle 16 (by dsimp [A]; omega)
    push_cast at h
    exact (show (16 : ℝ) ≤ 16 * (t : ℝ) by linarith).trans (h.trans hpower)
  have h2 : (↑(2 * t : ℕ) : ℝ) ≤ H ^ t :=
    (hle 2 (by dsimp [A]; omega)).trans hpower
  have ht1 : (t : ℝ) + 1 ≤ H ^ t := by
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    exact (show (t : ℝ) + 1 ≤ (↑(2 * t : ℕ) : ℝ) by push_cast; linarith).trans h2
  have htFact : (t.factorial : ℝ) ≤ H ^ t :=
    (show (t.factorial : ℝ) ≤ (t : ℝ) ^ t by exact_mod_cast Nat.factorial_le_pow t).trans
      (pow_le_pow_left₀ (by positivity) htH t)
  have hQ : sectorGrade M t ≤ H ^ (M * t) :=
    pow_le_pow_left₀ (by positivity) (hle M (by dsimp [A]; omega)) _
  have hF : L ^ (2 * t) * (↑(2 * t : ℕ) : ℝ) * ↑t.factorial ≤ H ^ (2 * t) * H ^ t * H ^ t := by
    exact mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hL) hLH _) h2 (by positivity) (by positivity))
      htFact (by positivity) (by positivity)
  change 16 * (↑t + 1) * (sectorGrade M t * _) ≤ H ^ (A * t)
  calc
    _ ≤ H ^ t * H ^ t * (H ^ (M * t) * (H ^ (2 * t) * H ^ t * H ^ t)) := by
      exact mul_le_mul (mul_le_mul h16 ht1 (by positivity) (by positivity))
        (mul_le_mul hQ hF (by positivity : 0 ≤ L ^ (2 * t) * (↑(2 * t : ℕ) : ℝ) * ↑t.factorial)
          (pow_nonneg hH0 _)) (mul_nonneg (by unfold sectorGrade; positivity)
          (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) (by positivity)) (by positivity)))
        (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg hH0 _))
    _ = H ^ ((M + 6) * t) := by
      simp only [← pow_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ hH₁ (Nat.mul_le_mul_right t (by dsimp [A]; omega))

/-- The full, high-topological-loss and tilted low-topological-loss sectors of
(S.11) on the same fixed-stratum WP cusp-label weights. The genus vectors are
the distinct elements of a finite set, and each has its original allocation. -/
theorem sublinear_fixed_stratum_bound :
    ∃ (C : ℝ) (n₀ A : ℕ), 4 ≤ C ∧ 2 ≤ n₀ ∧ 1 ≤ A ∧
    ∀ (g n h a k sigma b w B K Δ d r : ℕ) (s : Finset (Fin b → ℕ))
      (degree : Fin b → ℕ) (e : Fin w ↪ Fin b)
      (data : s → ComplementaryAllocation) (hblocks : ∀ i, (data i).blocks = b)
      (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P),
      let m := 2 * h + a + k - 2
      let t := r + m
      1 ≤ r → 1 ≤ m → n₀ ≤ n → C * ((n + t ^ 2 : ℕ) : ℝ) ≤ g →
      (∀ i (j : Fin b), (data i).genus (Fin.cast (hblocks i).symm j) = i.val j) →
      (∀ i (j : Fin b), (data i).degree (Fin.cast (hblocks i).symm j) = degree j) →
      (∀ i, univ.map (e.trans (Fin.castOrderIso (hblocks i).symm).toEquiv.toEmbedding) =
        (data i).stableVertices) →
      (∀ i, ((data i).g, (data i).n, (data i).carrierGenus, (data i).carrierCusps,
          (data i).slots, (data i).selfPairs, (data i).blocks) = (g, n, h, a, k, sigma, b)) →
      (∀ i, a + outsideForcedCusps (data i) = B) →
      (∀ i, (data i).K.toNat = K ∧ (data i).deltaTopology.toNat = Δ ∧
        (data i).baseDeficit.toNat = d) →
      (r ≤ d → (∑ i ∈ s.attach, sublinearTailWeight (data i) P G r) ≤
        (((A * t : ℕ) : ℝ) ^ (A * t)) * ((n : ℝ) ^ B / (g : ℝ) ^ d)) ∧
      (∑ i ∈ s.attach, sublinearTailWeight (data i) P G r) ≤
        (((A * t : ℕ) : ℝ) ^ (A * t)) * ((n : ℝ) ^ (r + 1) / (g : ℝ) ^ r) := by
  classical
  obtain ⟨C, ns, M, hC, hns, _, hSaddle⟩ := sublinear_label_sector_at_saddle
  obtain ⟨L, hL, hFactorial⟩ := sublinear_complementary_factorial_sector_bounds
  obtain ⟨A, hA, hAbsorb⟩ := absorb_stratum L M (by linarith)
  refine ⟨C, ns, A, hC, hns, hA, ?_⟩
  intro g n h a k sigma b w B K Δ d r s degree e data hblocks P G
  dsimp only
  intro hr hm hn hgen hgenusData hdegreeData hstableData hCommon hB hIndices
  let m := 2 * h + a + k - 2
  let t := r + m
  let x := primitiveSaddleX g n
  let W (i : s) := sublinearTailWeight (data i) P G r
  let F (i : s) := sublinearTopologyFactor (data i)
  let j (i : s) := (data i).outsideTopology.toNat
  let U := sectorGrade M t * (L ^ (2 * t) * (↑(2 * t : ℕ) : ℝ) * ↑t.factorial)
  have ht2 : 2 ≤ t := by dsimp [t]; omega
  have hn2 := hns.trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hgen4 : 4 * (n + t ^ 2) ≤ g := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (↑(n + t ^ 2 : ℕ) : ℝ))).trans hgen
  have hng : n ≤ g := by omega
  have hngR : (n : ℝ) ≤ g := by exact_mod_cast hng
  have hg0 : (0 : ℝ) < g := by linarith
  have hAbs := hAbsorb t ht2
  have hcoeff : 16 * (↑t + 1) * U ≤ sectorGrade A t := hAbs
  have hU : 0 ≤ U := by dsimp [U, sectorGrade]; positivity
  have hCoeffSmall : 16 * U ≤ sectorGrade A t := by
    have hT1 : 1 ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    calc
      _ ≤ 16 * (↑t + 1) * U :=
        mul_le_mul_of_nonneg_right (by linarith) hU
      _ ≤ _ := hcoeff
  change (r ≤ d → (∑ i ∈ s.attach, W i) ≤ sectorGrade A t * ((n : ℝ) ^ B / (g : ℝ) ^ d)) ∧
    (∑ i ∈ s.attach, W i) ≤ sectorGrade A t * ((n : ℝ) ^ (r + 1) / (g : ℝ) ^ r)
  by_cases hs : s.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hs
    let i : s := ⟨i₀, hi₀⟩
    let D := data i
    obtain ⟨hgD, hnD, hhD, haD, hkD, hσD, hbD⟩ :
        D.g = g ∧ D.n = n ∧ D.carrierGenus = h ∧ D.carrierCusps = a ∧
          D.slots = k ∧ D.selfPairs = sigma ∧ D.blocks = b := by
      simpa only [D, Prod.mk.injEq] using hCommon i
    have hmD : D.carrierComplexity.toNat = m := by
      unfold carrierComplexity m
      rw [hhD, haD, hkD]
      omega
    have hBD : D.baseCusps.toNat = B := by
      have hh : D.baseCusps = (D.carrierCusps : ℤ) + outsideForcedCusps D := by
        unfold baseCusps outsideForcedCusps
        push_cast
        ring
      rw [hh, haD]
      exact_mod_cast hB i
    have hwD : D.stableVertices.card = w := by
      rw [← hstableData i, card_map, card_univ, Fintype.card_fin]
    obtain ⟨hKD, hΔD, hdD⟩ := hIndices i
    change D.K.toNat = K at hKD
    change D.deltaTopology.toNat = Δ at hΔD
    change D.baseDeficit.toNat = d at hdD
    obtain ⟨_, hw1, hwb, hbm, hΔB, hKΔ, hd1, hBd⟩ :
        1 ≤ m ∧ 1 ≤ w ∧ w ≤ b ∧ b ≤ m + 2 ∧ Δ + B = m + b ∧
          K + Δ = 2 * g - 2 ∧ d + 1 = m + b ∧ B ≤ d + 1 := by
      simpa only [hmD, hwD, hbD, hΔD, hBD, hKD, hgD, hdD] using complementary_pattern_indices D
    have hw2 : w ≤ 2 * t := by dsimp [t]; omega
    have hκ (κ : ℕ) (hκt : κ ≤ t) :
        L ^ w * (w : ℝ) * (κ.factorial : ℝ) ≤ L ^ (2 * t) * (↑(2 * t : ℕ) : ℝ) * ↑t.factorial := by
      exact mul_le_mul
        (mul_le_mul (pow_le_pow_right₀ (by linarith : 1 ≤ L) hw2)
          (Nat.cast_le.mpr hw2) (by positivity) (by positivity))
        (Nat.cast_le.mpr (Nat.factorial_le hκt)) (by positivity) (by positivity)
    have hbounds := hSaddle (∅ : Finset s) data P G r g n h a k sigma b B 0
      hm hn hgen (Nat.zero_le _) (by simp) (by simp) (Or.inl rfl)
    have hxlo : (n : ℝ) / (16 * (g : ℝ)) ≤ x := hbounds.1
    have hxhi : x ≤ (n : ℝ) / g := hbounds.2.1
    have hx : 0 < x := (by positivity : 0 < (n : ℝ) / (16 * (g : ℝ))).trans_le hxlo
    have hSector (sector : Finset s) (κ ell : ℕ) (hκt : κ ≤ t) (hell : ell ≤ r)
        (hJ : ∀ i ∈ sector, κ ≤ j i)
        (hLow : ell = 0 ∨ ∀ i ∈ sector,
          extraCuspThreshold (data i) r = ell ∧ j i ≤ r) :
        (∑ i ∈ sector, W i) ≤ U *
          ((n : ℝ) * x ^ ((B : ℤ) - 1 + (ell : ℤ)) * (g : ℝ) ^ (-(Δ : ℤ) - (κ : ℤ))) := by
      let X := (n : ℝ) * x ^ ((B : ℤ) - 1 + (ell : ℤ))
      let Q := sectorGrade M t
      let Gpow := (g : ℝ) ^ (-(Δ : ℤ) - (κ : ℤ))
      have hsad := (hSaddle sector data P G r g n h a k sigma b B ell
        hm hn hgen hell (fun i _ => hCommon i) (fun i _ => hB i) hLow).2.2
      have hfac := hFactorial g n r m b w B K Δ κ s sector degree e data hblocks
        hgenusData hdegreeData hstableData (fun i => congrArg Prod.fst (hCommon i))
        (fun i => (hIndices i).1) hJ hr hm hw1 hwb hbm hΔB hKΔ hgen4 hκt
      change (∑ i ∈ sector, F i) ≤ L ^ w * w * (κ.factorial : ℝ) * Gpow at hfac
      have hfac' := hfac.trans (mul_le_mul_of_nonneg_right (hκ κ hκt) (by positivity : 0 ≤ Gpow))
      change (∑ i ∈ sector, W i) ≤ Q * X * (∑ i ∈ sector, F i) at hsad
      refine hsad.trans ((mul_le_mul_of_nonneg_left hfac' (by dsimp [Q, X, sectorGrade]; positivity)).trans_eq ?_)
      dsimp only [Q, U]
      ring
    have hid : Δ + B = d + 1 := hΔB.trans hd1.symm
    by_cases hrd : r ≤ d
    · have hh := hSector s.attach 0 0 (Nat.zero_le _) (Nat.zero_le _)
        (fun _ _ => Nat.zero_le _) (Or.inl rfl)
      have hp := sublinear_saddle_power_bound n g x B Δ d hn0 hg0 hx hxlo hxhi hid
      have hv : (∑ i ∈ s.attach, W i) ≤ sectorGrade A t * ((n : ℝ) ^ B / (g : ℝ) ^ d) := by
        rw [Nat.cast_zero, add_zero, sub_zero] at hh
        calc
          _ ≤ U * ((n : ℝ) * x ^ ((B : ℤ) - 1) * (g : ℝ) ^ (-(Δ : ℤ))) := hh
          _ ≤ U * (16 * ((n : ℝ) ^ B / (g : ℝ) ^ d)) := mul_le_mul_of_nonneg_left hp hU
          _ = 16 * U * ((n : ℝ) ^ B / (g : ℝ) ^ d) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hCoeffSmall (by positivity)
      refine ⟨fun _ => hv, hv.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (sublinear_large_base_deficit_power n g B d r hnR hngR hBd hrd)
        (by unfold sectorGrade; positivity)
    · refine ⟨fun h => (hrd h).elim, ?_⟩
      let q := r - d
      have hqd : d + q = r := by dsimp [q]; omega
      have hqr : q ≤ r := Nat.sub_le _ _
      have hqt : q ≤ t := hqr.trans (Nat.le_add_right _ _)
      let high := s.attach.filter fun i => q ≤ j i
      let low := s.attach.filter fun i => ¬q ≤ j i
      let sector (l : ℕ) := low.filter fun i => j i = l
      let T := (n : ℝ) ^ (r + 1) / (g : ℝ) ^ r
      have hT : 0 ≤ T := by dsimp [T]; positivity
      have htop : (∑ i ∈ high, W i) ≤ 16 * U * T := by
        have h0 := hSector high q 0 hqt (Nat.zero_le _) (fun i hi => (mem_filter.mp hi).2) (Or.inl rfl)
        rw [Nat.cast_zero, add_zero] at h0
        have hh := (sublinear_small_base_deficit_powers n g x B Δ d q 0
          hnR hngR hx hxlo hxhi hid hBd (Nat.zero_le _)).1
        rw [hqd] at hh
        exact h0.trans ((mul_le_mul_of_nonneg_left hh hU).trans_eq (by dsimp [T]; ring))
      have hbot (l : ℕ) (hl : l ∈ range q) : (∑ i ∈ sector l, W i) ≤ 16 * U * T := by
        have hlq : l < q := mem_range.mp hl
        have h0 := hSector (sector l) l (q - l) (le_of_lt hlq |>.trans hqt)
          ((Nat.sub_le _ _).trans hqr) (fun i hi => ((mem_filter.mp hi).2).ge) (Or.inr <| by
            intro i hi
            have hji : j i = l := (mem_filter.mp hi).2
            have hbase : (data i).baseDeficit.toNat = d := (hIndices i).2.2
            have hj0 : 0 ≤ (data i).outsideTopology := (data i).deficit_split.2.2.2.2.1
            have hd0 : 0 ≤ (data i).baseDeficit := by
              have hh : 1 ≤ (data i).carrierComplexity := (data i).carrier_stable
              have hb : 1 ≤ (data i).blocks := Nat.zero_lt_of_lt (data i).root.isLt
              have hbZ : (1 : ℤ) ≤ (data i).blocks := by exact_mod_cast hb
              unfold baseDeficit
              omega
            refine ⟨?_, by rw [hji]; omega⟩
            unfold extraCuspThreshold
            change (data i).outsideTopology.toNat = l at hji
            dsimp [q] at hqd ⊢
            omega)
        have hh := (sublinear_small_base_deficit_powers n g x B Δ d q l hnR hngR hx hxlo hxhi
          hid hBd hlq.le).2
        rw [hqd] at hh
        rw [Nat.cast_sub hlq.le] at h0
        have hpow : (B : ℤ) - 1 + ((q : ℤ) - l) = (B : ℤ) - 1 + q - l := by ring
        rw [hpow] at h0
        exact h0.trans ((mul_le_mul_of_nonneg_left hh hU).trans_eq (by dsimp [T]; ring))
      have hpart : (∑ i ∈ s.attach, W i) =
          (∑ i ∈ high, W i) + ∑ l ∈ range q, ∑ i ∈ sector l, W i := by
        have hp : (∑ l ∈ range q, ∑ i ∈ sector l, W i) = ∑ i ∈ low, W i :=
          sum_fiberwise_of_maps_to (s := low) (g := j)
            (fun i hi => mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hi).2)) W
        rw [hp]
        exact (sum_filter_add_sum_filter_not s.attach (fun i => q ≤ j i) W).symm
      have hcount : (q : ℝ) + 1 ≤ (t : ℝ) + 1 := by
        have hh : (q : ℝ) ≤ t := by exact_mod_cast hqt
        linarith
      rw [hpart]
      calc
        _ ≤ 16 * U * T + ∑ l ∈ range q, 16 * U * T :=
          add_le_add htop (sum_le_sum hbot)
        _ = 16 * ((q : ℝ) + 1) * U * T := by
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
        _ ≤ 16 * ((t : ℝ) + 1) * U * T := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by norm_num)) hU) hT
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hT
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    constructor
    · intro _
      simp only [attach_empty, sum_empty]
      unfold sectorGrade
      positivity
    · simp only [attach_empty, sum_empty]
      unfold sectorGrade
      positivity

end WP.V5.RootFunctional
