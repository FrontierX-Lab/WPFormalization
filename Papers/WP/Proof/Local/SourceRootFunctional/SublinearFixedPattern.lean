import Papers.WP.Proof.Local.SourceRootFunctional.SublinearFixedStratum
import Papers.WP.Proof.Local.SourceRootFunctional.SublinearStrata

/-! The original fixed-pattern genus sum, over all stable strata in (S.11). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace WP.V5.RootFunctional

open Finset WP.External WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation
open WP.V5.Stage1.CriticalMovingNumerics

universe u v

private theorem absorb_stable_masks (A t b : ℕ) (hA : 1 ≤ A) (ht : 1 ≤ t)
    (hb : b ≤ 3 * t) :
    (2 ^ b : ℝ) * ((↑(A * t : ℕ) : ℝ) ^ (A * t)) ≤
      (↑((A + 3) * t : ℕ) : ℝ) ^ ((A + 3) * t) := by
  let Z := (↑((A + 3) * t : ℕ) : ℝ)
  have hZD : 2 ≤ (A + 3) * t := calc
    2 ≤ A + 3 := by omega
    _ ≤ (A + 3) * t := Nat.le_mul_of_pos_right _ (by omega)
  have hZ : (2 : ℝ) ≤ Z := by
    dsimp only [Z]
    exact_mod_cast hZD
  have hBase : (↑(A * t : ℕ) : ℝ) ≤ Z := by
    dsimp only [Z]
    exact_mod_cast Nat.mul_le_mul_right t (show A ≤ A + 3 by omega)
  have hExp : b + A * t ≤ (A + 3) * t := by
    rw [Nat.add_mul]
    omega
  calc
    _ ≤ Z ^ b * Z ^ (A * t) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hZ b)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hBase _) (by positivity) (by positivity)
    _ = Z ^ (b + A * t) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hExp

/-- The last (S.11) bound for the literal fixed-pattern WP sum, with each
exterior genus vector counted once and all its stable strata included.
Only original carrier data, the shared degree vector and the original
sublinear genus regime are assumptions. -/
theorem sublinear_fixed_pattern_bound :
    ∃ (C : ℝ) (n₀ A : ℕ), 4 ≤ C ∧ 2 ≤ n₀ ∧ 1 ≤ A ∧
    ∀ (g n h a k sigma b r : ℕ) (s : Finset (Fin b → ℕ))
      (degree : Fin b → ℕ) (data : s → ComplementaryAllocation)
      (hblocks : ∀ i, (data i).blocks = b) (P : PsiTheory)
      (G : WeilPeterssonGeometry.{u,v} P),
      let m := 2 * h + a + k - 2
      let t := r + m
      1 ≤ r → 1 ≤ m → n₀ ≤ n → C * ((n + t ^ 2 : ℕ) : ℝ) ≤ g →
      (∀ i (j : Fin b), (data i).genus (Fin.cast (hblocks i).symm j) = i.val j) →
      (∀ i (j : Fin b), (data i).degree (Fin.cast (hblocks i).symm j) = degree j) →
      (∀ i, ((data i).g, (data i).n, (data i).carrierGenus, (data i).carrierCusps,
          (data i).slots, (data i).selfPairs) = (g, n, h, a, k, sigma)) →
      (∑ i ∈ s.attach, sublinearTailWeight (data i) P G r) ≤
        (((A * t : ℕ) : ℝ) ^ (A * t)) * ((n : ℝ) ^ (r + 1) / (g : ℝ) ^ r) := by
  classical
  obtain ⟨C, n₀, A, hC, hn₀, hA, stratumBound⟩ := sublinear_fixed_stratum_bound
  refine ⟨C, n₀, A + 3, hC, hn₀, by omega, ?_⟩
  intro g n h a k sigma b r s degree data hblocks P G
  dsimp only
  intro hr hm hn hgen hGenus hDegree hCommon
  let m := 2 * h + a + k - 2
  let t := r + m
  let W (i : s) := sublinearTailWeight (data i) P G r
  let tail := (n : ℝ) ^ (r + 1) / (g : ℝ) ^ r
  let U := (((A * t : ℕ) : ℝ) ^ (A * t)) * tail
  change (∑ i ∈ s.attach, W i) ≤ (((((A + 3) * t : ℕ)) : ℝ) ^ ((A + 3) * t)) * tail
  by_cases hs : s.Nonempty
  · have hf (i : s) :
        (data i).g = g ∧ (data i).n = n ∧ (data i).carrierGenus = h ∧
          (data i).carrierCusps = a ∧ (data i).slots = k ∧ (data i).selfPairs = sigma := by
      simpa only [Prod.mk.injEq] using hCommon i
    obtain ⟨v, hv⟩ := hs
    let i : s := ⟨v, hv⟩
    have hmD : (data i).carrierComplexity.toNat = m := by
      unfold carrierComplexity m
      rw [(hf i).2.2.1, (hf i).2.2.2.1, (hf i).2.2.2.2.1]
      omega
    have hbm := (complementary_pattern_indices (data i)).2.2.2.1
    rw [hblocks i, hmD] at hbm
    have hbt : b ≤ 3 * t := by dsimp [t]; omega
    have ht : 1 ≤ t := by dsimp [t]; omega
    let hb (i : s) (_ : i ∈ s.attach) : (data i).blocks = b := hblocks i
    have hTail : 0 ≤ tail := by dsimp only [tail]; positivity
    refine (sum_stable_mask_le s.attach data hb W U
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hTail) ?_).trans ?_
    · intro mask hFiber
      let fiber := s.attach.filter (fun i => allocationStableMask s.attach data hb i = mask)
      obtain ⟨i₀, hi₀⟩ := hFiber
      let projection : s ↪ (Fin b → ℕ) := ⟨Subtype.val, Subtype.val_injective⟩
      let s' := fiber.map projection
      let D₀ := data i₀
      let B := a + outsideForcedCusps D₀
      let K := D₀.K.toNat
      let Δ := D₀.deltaTopology.toNat
      let d := D₀.baseDeficit.toNat
      let owner (j : s') : s := ⟨j.val, by
        obtain ⟨i, _, hi⟩ := mem_map.mp j.property
        change i.val = j.val at hi
        exact hi ▸ i.property⟩
      have hOwner (j : s') : owner j ∈ fiber := by
        obtain ⟨i, hi, hEq⟩ := mem_map.mp j.property
        have he : i = owner j := Subtype.ext hEq
        exact he ▸ hi
      have hMask (i : s) (hi : i ∈ fiber) : stableMask (data i) (hblocks i) = mask := by
        have hs := mem_filter.mp hi
        rw [← hs.2, allocationStableMask_of_mem _ _ _ hs.1]
      have hBack (j : s') :
          univ.map ((stableMaskEnumeration mask).trans
            (Fin.castOrderIso (hblocks (owner j)).symm).toEquiv.toEmbedding) =
            (data (owner j)).stableVertices :=
        univ_map_stableMaskEnumeration_castBack (data (owner j)) (hblocks (owner j))
          (hMask _ (hOwner j))
      have hIndices (j : s') : a + outsideForcedCusps (data (owner j)) = B ∧
          (data (owner j)).K.toNat = K ∧ (data (owner j)).deltaTopology.toNat = Δ ∧
            (data (owner j)).baseDeficit.toNat = d := by
        let i := owner j
        have shared := stableMask_common_indices (data i) D₀ (hblocks i) (hblocks i₀) degree
          (hDegree i) (hDegree i₀) ((hMask i (hOwner j)).trans (hMask i₀ hi₀).symm)
          ((hf i).1.trans (hf i₀).1.symm)
          ((hf i).2.2.1.trans (hf i₀).2.2.1.symm)
          ((hf i).2.2.2.1.trans (hf i₀).2.2.2.1.symm)
          ((hf i).2.2.2.2.1.trans (hf i₀).2.2.2.2.1.symm)
        refine ⟨?_, congrArg Int.toNat shared.2.2.2.2.2.1,
          congrArg Int.toNat shared.2.2.2.2.2.2, ?_⟩
        · change a + outsideForcedCusps (data i) = a + outsideForcedCusps D₀
          unfold outsideForcedCusps
          rw [shared.1, shared.2.1]
        · change (data i).baseDeficit.toNat = D₀.baseDeficit.toNat
          unfold baseDeficit carrierComplexity
          rw [(hf i).2.2.1, (hf i).2.2.2.1, (hf i).2.2.2.2.1, hblocks i]
          change _ = (2 * ((data i₀).carrierGenus : ℤ) + (data i₀).carrierCusps +
              (data i₀).slots - 2 + (data i₀).blocks - 1).toNat
          rw [(hf i₀).2.2.1, (hf i₀).2.2.2.1, (hf i₀).2.2.2.2.1, hblocks i₀]
      have hWsum : (∑ j ∈ s'.attach, W (owner j)) = ∑ i ∈ fiber, W i := by
        symm
        apply sum_bij (fun i hi => (⟨i.val, mem_map.mpr ⟨i, hi, rfl⟩⟩ : s'))
        · intro i hi; exact mem_attach _ _
        · intro i₁ _ i₂ _ he
          exact Subtype.ext (congrArg (fun j : s' => j.val) he)
        · intro j _
          obtain ⟨i, hi, he⟩ := mem_map.mp j.property
          exact ⟨i, hi, Subtype.ext he⟩
        · intro i hi
          exact congrArg W (show i = owner ⟨i.val, mem_map.mpr ⟨i, hi, rfl⟩⟩ from
            Subtype.ext rfl)
      have hBound := (stratumBound g n h a k sigma b mask.card B K Δ d r s' degree
        (stableMaskEnumeration mask) (data ∘ owner) (fun j => hblocks (owner j)) P G
        hr hm hn hgen (fun j => hGenus (owner j)) (fun j => hDegree (owner j)) hBack
        (fun j => by
          simp only [Function.comp_apply]
          obtain ⟨hg, hn, hh, ha, hk, hσ⟩ := hf (owner j)
          rw [hg, hn, hh, ha, hk, hσ, hblocks])
        (fun j => (hIndices j).1) (fun j => (hIndices j).2)).2
      change (∑ j ∈ s'.attach, W (owner j)) ≤ U at hBound
      exact hWsum ▸ hBound
    · calc
        _ = ((2 ^ b : ℝ) * (↑(A * t : ℕ) : ℝ) ^ (A * t)) * tail := by
          dsimp only [U]
          ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_stable_masks A t b hA ht hbt) hTail
  · have he : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    exact (sum_eq_zero (fun i _ => False.elim (by simpa [he] using i.property))).le.trans
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by dsimp only [tail]; positivity))

end WP.V5.RootFunctional
