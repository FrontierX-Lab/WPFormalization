import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformClockRotationDiscrepancy

/-! The actual scalar-bridge sample includes its original zero anchor. Moving the
origin on the circle and adding this one anchor preserves uniform rank approximation. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

theorem originalClockEmpiricalCDFOpen_rank (n : ℕ) (p : Fin n → ℝ)
    (hp : Function.Injective p) (i : Fin n) :
    originalClockEmpiricalCDFOpen n p (sortedOriginalUniformTimes n p i) = (i.val : ℝ) / n := by
  let σ := Tuple.sort p
  let q := sortedOriginalUniformTimes n p
  have hq : StrictMono q := (Tuple.monotone_sort p).strictMono_of_injective (hp.comp σ.injective)
  change (∑ k : Fin n, (if p k < q i then (1 : ℝ) else 0)) / n = _
  rw [← Equiv.sum_comp σ (fun k => if p k < q i then (1 : ℝ) else 0)]
  change (∑ k : Fin n, (if q k < q i then (1 : ℝ) else 0)) / n = _
  have hFilter : (Finset.univ : Finset (Fin n)).filter (fun k => q k < q i) =
      Finset.Iio i := by
    ext k
    simp [hq.lt_iff_lt]
  rw [← Finset.sum_filter, hFilter]
  simp [Fin.card_Iio]

private theorem originalClockEmpiricalCDFOpen_bounds (n : ℕ) (p : Fin n → ℝ) (t : ℝ) :
    originalClockEmpiricalCDFOpen n p t ∈ Icc (0 : ℝ) 1 := by
  unfold originalClockEmpiricalCDFOpen
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num)
    (Nat.cast_nonneg _), ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · have h : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply (div_le_iff₀ h).2
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split <;> norm_num
      _ = _ := by simp

/-- Inserting one original clock point changes the empirical lower distribution by at
most one over the new sample size. -/
theorem originalClockEmpiricalCDFOpen_prepend_bound (n : ℕ) (hn : n ≠ 0)
    (p : Fin n → ℝ) (a t : ℝ) :
    |originalClockEmpiricalCDFOpen (n + 1) (Fin.cons a p) t - originalClockEmpiricalCDFOpen n p t| ≤
      1 / ((n : ℝ) + 1) := by
  let F := originalClockEmpiricalCDFOpen n p t
  let q : ℝ := if a < t then 1 else 0
  have hF : F ∈ Icc (0 : ℝ) 1 := originalClockEmpiricalCDFOpen_bounds n p t
  have hq : q ∈ Icc (0 : ℝ) 1 := by dsimp [q]; split <;> norm_num
  have hN : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hNext : (n : ℝ) + 1 ≠ 0 := by positivity
  have hExact : originalClockEmpiricalCDFOpen (n + 1) (Fin.cons a p) t - F =
      (q - F) / ((n : ℝ) + 1) := by
    unfold F originalClockEmpiricalCDFOpen
    rw [Fin.sum_univ_succ, Nat.cast_add, Nat.cast_one]
    simp only [Fin.cons_zero, Fin.cons_succ]
    dsimp [q]
    field_simp [hN, hNext]
    ring
  change |originalClockEmpiricalCDFOpen (n + 1) (Fin.cons a p) t - F| ≤ _
  rw [hExact, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact abs_le.mpr ⟨by linarith [hF.2, hq.1], by linarith [hF.1, hq.2]⟩

theorem originalClockRotate_injectiveOn (a : ℝ) :
    InjOn (originalClockRotate a) (Ico (0 : ℝ) 1) := by
  intro x hx y hy h
  unfold originalClockRotate at h
  split_ifs at h <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem zero_cons_originalClock_injective (n : ℕ) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hd : Function.Injective p) :
    Function.Injective (Fin.cons 0 p : Fin (n + 1) → ℝ) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases (fun _ => rfl) (fun j h => ?_) j
    have h' : 0 = p j := h
    exact ((hp j).1.ne h').elim
  · refine Fin.cases (fun h => ?_) (fun j h => ?_) j
    · have h' : p i = 0 := h
      exact ((hp i).1.ne h'.symm).elim
    · exact congrArg Fin.succ (hd h)

/-- The sample clock read by the rooted scalar bridge consists of the actual rotated
original prefix plus the original zero anchor, all in physical order. -/
def sortedRotatedOriginalAnchoredClock (n : ℕ) (a : ℝ) (p : ℕ → ℝ) : Fin (n + 1) → ℝ :=
  sortedOriginalUniformTimes (n + 1)
    (originalClockRotate a ∘ (Fin.cons 0 (prefixOriginalUniformClock n p)))

/-- Uniform rank convergence after any physical rotation, with the actual extra
zero anchor that occurs in the original scalar bridge sampling law. -/
theorem originalUniformClockSequence_ae_rotated_anchored_ordered_rank_close :
    ∀ᵐ p ∂originalUniformClockSequence, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ a ∈ Ico (0 : ℝ) 1, ∀ i : Fin (n + 1),
        |sortedRotatedOriginalAnchoredClock n a p i - (i.val : ℝ) / ((n : ℝ) + 1)| < ε := by
  filter_upwards [originalUniformClock_empiricalCDF_ae_uniform,
    originalUniformClockSequence_ae_mem_unit, originalUniformClockSequence_ae_prefix_injective]
    with p hCDF hpI hpD
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (2 / ε))
  filter_upwards [hCDF (ε / 8) (by positivity), eventually_ge_atTop N] with n hUniform hn
  have hLarge : (max (1 : ℝ) (2 / ε)) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans ((le_max_left _ _).trans_lt hLarge)
  have hn0 : n ≠ 0 := by exact_mod_cast hnPos.ne'
  have hSmall : 1 / ((n : ℝ) + 1) < ε / 2 := by
    have h := (div_lt_iff₀ hε).1 ((le_max_right (1 : ℝ) (2 / ε)).trans_lt hLarge)
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    nlinarith
  intro a ha i
  let q := prefixOriginalUniformClock n p
  let R := originalClockRotate a
  let z : Fin (n + 1) → ℝ := Fin.cons 0 q
  let w := R ∘ z
  let t := sortedOriginalUniformTimes (n + 1) w i
  have hq (i : Fin n) : q i ∈ Ioo (0 : ℝ) 1 := hpI i.val
  have hz (i : Fin (n + 1)) : z i ∈ Ico (0 : ℝ) 1 := by
    refine Fin.cases ⟨le_rfl, zero_lt_one⟩ (fun j => ⟨(hq j).1.le, (hq j).2⟩) i
  have hw : Function.Injective w := fun _ _ he =>
    (zero_cons_originalClock_injective n hq (hpD n))
      (originalClockRotate_injectiveOn a (hz _) (hz _) he)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    have hb := originalClockRotate_mem_unit ha (hz (Tuple.sort w i))
    exact ⟨hb.1, hb.2.le⟩
  have hOpen (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      |originalClockEmpiricalCDFOpen n q x - x| < 2 * (ε / 8) :=
    originalClockEmpiricalCDFOpen_close_of_closed n q (by positivity) hUniform hx
  have hRot := originalClockEmpiricalCDFOpen_rotation_close n hn0 q
    (fun j => ⟨(hq j).1.le, (hq j).2⟩) hOpen ha ht
  have hAug := originalClockEmpiricalCDFOpen_prepend_bound n hn0 (R ∘ q) (R 0) t
  have hEq : (Fin.cons (R 0) (R ∘ q) : Fin (n + 1) → ℝ) = w := by
    funext j
    exact Fin.cases rfl (fun _ => rfl) j
  rw [hEq] at hAug
  let A := originalClockEmpiricalCDFOpen (n + 1) w t
  let B := originalClockEmpiricalCDFOpen n (R ∘ q) t
  have hTriangle : |A - t| ≤ |A - B| + |B - t| := by
    rw [show A - t = (A - B) + (B - t) by ring]
    exact abs_add_le _ _
  have h := hTriangle.trans (add_le_add hAug hRot.le)
  have hL : |originalClockEmpiricalCDFOpen (n + 1) w t - t| < ε :=
    h.trans_lt (by linarith)
  rw [show originalClockEmpiricalCDFOpen (n + 1) w t =
    (i.val : ℝ) / ((n : ℝ) + 1) from by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (originalClockEmpiricalCDFOpen_rank _ w hw i)] at hL
  change |t - (i.val : ℝ) / ((n : ℝ) + 1)| < ε
  rwa [abs_sub_comm]

end WP.V5.Brownian.MeasuredReroot
