import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityPathSplit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityMeshModulus

/-! Joint mesh control from the two original blocks of a conditioned traversal. -/

noncomputable section

set_option autoImplicit false

open Set

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1

private theorem arityTime_dist_le_one (s t : ArityTime) : |(t : ℝ) - (s : ℝ)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [s.2.1, s.2.2, t.2.1, t.2.2]

private theorem scaledArityTimeGap (n r : ℝ) (hn : 0 ≤ n) (hr : 0 < r) (hNr : n ≤ 3 * r)
    (k : ℕ) (s t u v : ArityTime) (a : ℝ)
    (hu : r * (u : ℝ) = n * (s : ℝ) - a) (hv : r * (v : ℝ) = n * (t : ℝ) - a)
    (hGap : k = 0 ∨ |(t : ℝ) - (s : ℝ)| ≤ (1 / 32 : ℝ) ^ (k + 1)) :
    |(v : ℝ) - (u : ℝ)| ≤ (1 / 32 : ℝ)^k := by
  rcases hGap with h | h
  · subst k
    rw [pow_zero]
    exact arityTime_dist_le_one u v
  · have heq : (v : ℝ) - (u : ℝ) = n / r * ((t : ℝ) - (s : ℝ)) := by
      field_simp [hr.ne']
      linarith
    have hR : n / r ≤ 3 := (div_le_iff₀ hr).2 hNr
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg hn hr.le)]
    refine (mul_le_mul hR h (abs_nonneg _) (by norm_num)).trans ?_
    rw [pow_succ]
    have hk : 0 ≤ (1 / 32 : ℝ)^k := by positivity
    linarith

private theorem scaledHeightAbs_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : ℝ) :
    |a * x| ≤ |x| := by
  rw [abs_mul, abs_of_nonneg ha0]
  exact mul_le_of_le_one_left (abs_nonneg _) ha1

/-- If both original blocks obey the mesh modulus, so does the original
full path after the literal time and height changes at their seam. -/
theorem actualMarkedWordArityPath_meshBounded_of_blocks {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hNm : m + k ≤ 3 * m) (hNk : m + k ≤ 3 * k)
    (x : Fin (m + k) → ℕ × ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hP : actualMarkedWordArityPath (actualMarkedWordPartition m k x).1 ∈
      actualMarkedArityMeshBounded L)
    (hQ : actualMarkedWordArityPath (actualMarkedWordPartition m k x).2 ∈
      actualMarkedArityMeshBounded L) :
    actualMarkedWordArityPath x ∈ actualMarkedArityMeshBounded (260 * L) := by
  let N : ℝ := (m + k : ℕ)
  let F := actualMarkedWordArityPath x
  let P := actualMarkedWordArityPath (actualMarkedWordPartition m k x).1
  let Q := actualMarkedWordArityPath (actualMarkedWordPartition m k x).2
  let α := Real.sqrt (m : ℝ) / Real.sqrt N
  let β := Real.sqrt (k : ℝ) / Real.sqrt N
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < m + k)
  have hmN : (m : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.le_add_right m k
  have hkN : (k : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.le_add_left k m
  have hNm' : N ≤ 3 * (m : ℝ) := by dsimp [N]; exact_mod_cast hNm
  have hNk' : N ≤ 3 * (k : ℝ) := by dsimp [N]; exact_mod_cast hNk
  have hα₀ : 0 ≤ α := by dsimp [α]; positivity
  have hβ₀ : 0 ≤ β := by dsimp [β]; positivity
  have hα₁ : α ≤ 1 := (div_le_one (Real.sqrt_pos.2 hN)).2 (Real.sqrt_le_sqrt hmN)
  have hβ₁ : β ≤ 1 := (div_le_one (Real.sqrt_pos.2 hN)).2 (Real.sqrt_le_sqrt hkN)
  let c : ArityTime := ⟨(m : ℝ) / N,
    ⟨by positivity, (div_le_one hN).2 hmN⟩⟩
  have hc : N * (c : ℝ) = (m : ℝ) := by dsimp [c]; field_simp [hN.ne']
  let I (s : ArityTime) (hs : N * (s : ℝ) ≤ (m : ℝ)) : ArityTime :=
    ⟨N * (s : ℝ) / (m : ℝ), ⟨by positivity [s.2.1], (div_le_one hm').2 hs⟩⟩
  let J (s : ArityTime) (hs : (m : ℝ) ≤ N * (s : ℝ)) : ArityTime :=
    ⟨(N * (s : ℝ) - (m : ℝ)) / (k : ℝ), by
      refine ⟨div_nonneg (sub_nonneg.mpr hs) hk'.le, (div_le_one hk').2 ?_⟩
      have h := mul_le_of_le_one_right hN.le s.2.2
      dsimp [N] at h ⊢
      push_cast at h ⊢
      linarith⟩
  have hI (s : ArityTime) (hs : N * (s : ℝ) ≤ (m : ℝ)) :
      (m : ℝ) * (I s hs : ℝ) = N * (s : ℝ) := by dsimp [I]; field_simp [hm'.ne']
  have hJ (s : ArityTime) (hs : (m : ℝ) ≤ N * (s : ℝ)) :
      (k : ℝ) * (J s hs : ℝ) = N * (s : ℝ) - (m : ℝ) := by dsimp [J]; field_simp [hk'.ne']
  have hF1 (s : ArityTime) (hs : N * (s : ℝ) ≤ (m : ℝ)) :
      F s = α * P (I s hs) := actualMarkedWordArityPath_firstBlock m k hm x s _ (hI s hs)
  have hF2 (s : ArityTime) (hs : (m : ℝ) ≤ N * (s : ℝ)) :
      F s = α * P ⟨1, by simp⟩ + β * Q (J s hs) :=
    actualMarkedWordArityPath_lastBlock m k hm hk x s _ (hJ s hs)
  have hLeft (j : ℕ) (s t : ArityTime) (hs : N * (s : ℝ) ≤ (m : ℝ))
      (ht : N * (t : ℝ) ≤ (m : ℝ))
      (hGap : j = 0 ∨ |(t : ℝ) - (s : ℝ)| ≤ (1 / 32 : ℝ)^(j + 1)) :
      |F t - F s| ≤ 65 * L * (1 / 2 : ℝ)^j := by
    have hGap' := scaledArityTimeGap N (m : ℝ) hN.le hm' hNm' j s t (I s hs) (I t ht) 0
      (by simpa only [sub_zero] using hI s hs) (by simpa only [sub_zero] using hI t ht) hGap
    rw [hF1 s hs, hF1 t ht, ← mul_sub]
    exact (scaledHeightAbs_le hα₀ hα₁ _).trans
      (actualMarkedArityMesh_modulus hP hL j _ _ hGap')
  have hRight (j : ℕ) (s t : ArityTime) (hs : (m : ℝ) ≤ N * (s : ℝ))
      (ht : (m : ℝ) ≤ N * (t : ℝ))
      (hGap : j = 0 ∨ |(t : ℝ) - (s : ℝ)| ≤ (1 / 32 : ℝ)^(j + 1)) :
      |F t - F s| ≤ 65 * L * (1 / 2 : ℝ)^j := by
    have hGap' := scaledArityTimeGap N (k : ℝ) hN.le hk' hNk' j s t (J s hs) (J t ht)
      (m : ℝ) (hJ s hs) (hJ t ht) hGap
    rw [hF2 s hs, hF2 t ht]
    have hEq :
        α * P ⟨1, by simp⟩ + β * Q (J t ht) - (α * P ⟨1, by simp⟩ + β * Q (J s hs)) =
          β * (Q (J t ht) - Q (J s hs)) := by ring
    rw [hEq]
    exact (scaledHeightAbs_le hβ₀ hβ₁ _).trans
      (actualMarkedArityMesh_modulus hQ hL j _ _ hGap')
  have hAll (j : ℕ) (s t : ArityTime) (hst : (s : ℝ) ≤ (t : ℝ))
      (hGap : j = 0 ∨ |(t : ℝ) - (s : ℝ)| ≤ (1 / 32 : ℝ)^(j + 1)) :
      |F t - F s| ≤ 130 * L * (1 / 2 : ℝ)^j := by
    have hLong : 65 * L * (1 / 2 : ℝ)^j ≤ 130 * L * (1 / 2 : ℝ)^j := by
      gcongr
      norm_num
    by_cases ht : N * (t : ℝ) ≤ (m : ℝ)
    · exact (hLeft j s t ((mul_le_mul_of_nonneg_left hst hN.le).trans ht) ht hGap).trans hLong
    by_cases hs : (m : ℝ) ≤ N * (s : ℝ)
    · exact (hRight j s t hs (le_of_lt (lt_of_not_ge ht)) hGap).trans hLong
    have hsC : (s : ℝ) ≤ (c : ℝ) :=
      (le_div_iff₀ hN).2 (by simpa only [mul_comm] using le_of_lt (lt_of_not_ge hs))
    have hCt : (c : ℝ) ≤ (t : ℝ) :=
      (div_le_iff₀ hN).2 (by simpa only [mul_comm] using le_of_lt (lt_of_not_ge ht))
    have hLeftGap : j = 0 ∨ |(c : ℝ) - (s : ℝ)| ≤ (1 / 32 : ℝ)^(j + 1) :=
      hGap.imp_right fun h => by
        rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
        rw [abs_of_nonneg (sub_nonneg.mpr hsC)]
        linarith
    have hRightGap : j = 0 ∨ |(t : ℝ) - (c : ℝ)| ≤ (1 / 32 : ℝ)^(j + 1) :=
      hGap.imp_right fun h => by
        rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
        rw [abs_of_nonneg (sub_nonneg.mpr hCt)]
        linarith
    have h₁ := hLeft j s c (le_of_lt (lt_of_not_ge hs)) hc.le hLeftGap
    have h₂ := hRight j c t hc.ge (le_of_lt (lt_of_not_ge ht)) hRightGap
    have hAbs := abs_add_le (F t - F c) (F c - F s)
    rw [sub_add_sub_cancel] at hAbs
    exact hAbs.trans ((add_le_add h₂ h₁).trans_eq (by ring))
  intro j i hi
  let s := actualMarkedArityMesh j i
  let t := actualMarkedArityMesh j (i + 1)
  have hGap : (t : ℝ) - (s : ℝ) = ((32 : ℝ)^j)⁻¹ := actualMarkedArityMesh_step hi
  have hst : (s : ℝ) ≤ (t : ℝ) := sub_nonneg.mp (hGap ▸ by positivity)
  change |F t - F s| ≤ 260 * L * (1 / 2 : ℝ)^j
  cases j with
  | zero => exact (hAll 0 s t hst (Or.inl rfl)).trans (by norm_num; linarith)
  | succ j =>
    have hGap' : |(t : ℝ) - (s : ℝ)| ≤ (1 / 32 : ℝ)^(j + 1) := by
      rw [hGap, abs_of_nonneg (by positivity), div_pow, one_pow, one_div]
    exact (hAll j s t hst (Or.inr hGap')).trans_eq (by rw [pow_succ]; ring)

end WP.V5.Brownian.BC.OrdinaryOffspring
