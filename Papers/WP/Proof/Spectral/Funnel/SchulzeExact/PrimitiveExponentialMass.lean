import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalUniformPrimitiveCount

/-! Genuine original primitive exponential mass over the full waist family.
The count is uniform before any pinching class is removed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Real Set
open scoped NNReal

private theorem length_bin_card (s : ℝ≥0) (A : Finset (Classes.Primitive (sourceGroup s)))
    (n : ℕ)
    (hf : Set.Finite {a : Classes.Primitive (sourceGroup s) |
      Classes.length (sourceGroup s) a ≤ (n : ℝ) + 1}) :
    (A.filter (fun a => ⌊Classes.length (sourceGroup s) a⌋₊ = n)).card ≤
      Nat.card {a : Classes.Primitive (sourceGroup s) //
        Classes.length (sourceGroup s) a ≤ (n : ℝ) + 1} := by
  classical
  have hsub : (↑(A.filter (fun a => ⌊Classes.length (sourceGroup s) a⌋₊ = n)) :
      Set (Classes.Primitive (sourceGroup s))) ⊆
      {a | Classes.length (sourceGroup s) a ≤ (n : ℝ) + 1} := by
    intro a ha
    have he := (Finset.mem_filter.mp ha).2
    have hl := Nat.lt_floor_add_one (Classes.length (sourceGroup s) a)
    rw [he] at hl
    exact hl.le
  have hc := Set.ncard_le_ncard hsub hf
  change (A.filter (fun a => ⌊Classes.length (sourceGroup s) a⌋₊ = n)).card ≤
    ({a : Classes.Primitive (sourceGroup s) | Classes.length (sourceGroup s) a ≤ (n : ℝ) + 1} : Set _).ncard
  simpa only [Set.ncard_coe_finset] using hc

private theorem finite_exponential_sum (s : ℝ≥0) (C a : ℝ) (hC : 0 < C) (ha : 1 < a)
    (hcount : ∀ r : ℝ, 0 < r →
      Set.Finite {p : Classes.Primitive (sourceGroup s) | Classes.length (sourceGroup s) p ≤ r} ∧
        (Nat.card {p : Classes.Primitive (sourceGroup s) //
          Classes.length (sourceGroup s) p ≤ r} : ℝ) ≤ C * exp r)
    (A : Finset (Classes.Primitive (sourceGroup s))) :
    ∑ p ∈ A, exp (-a * Classes.length (sourceGroup s) p) ≤
      C * exp 1 / (1 - exp (1 - a)) := by
  classical
  let bin := fun p : Classes.Primitive (sourceGroup s) => ⌊Classes.length (sourceGroup s) p⌋₊
  let q := exp (1 - a)
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun n : ℕ => (C * exp 1) * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hbin (n : ℕ) :
      ∑ p ∈ A.filter (fun p => bin p = n), exp (-a * Classes.length (sourceGroup s) p) ≤
        (C * exp 1) * q ^ n := by
    have hb := hcount ((n : ℝ) + 1) (by positivity)
    have hc := length_bin_card s A n hb.1
    have hle : (A.filter (fun p => bin p = n)).card ≤
        Nat.card {p : Classes.Primitive (sourceGroup s) //
          Classes.length (sourceGroup s) p ≤ (n : ℝ) + 1} := hc
    have he : ∑ p ∈ A.filter (fun p => bin p = n), exp (-a * Classes.length (sourceGroup s) p) ≤
        ((A.filter (fun p => bin p = n)).card : ℝ) * exp (-a * (n : ℝ)) := by
      calc
        _ ≤ ∑ _p ∈ A.filter (fun p => bin p = n), exp (-a * (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          have hn := (Finset.mem_filter.mp hp).2
          have hl := Nat.floor_le (Classes.length_pos (sourceGroup s) p).le
          change (bin p : ℝ) ≤ Classes.length (sourceGroup s) p at hl
          rw [hn] at hl
          exact exp_le_exp.mpr (by nlinarith)
        _ = _ := by simp
    calc
      _ ≤ ((A.filter (fun p => bin p = n)).card : ℝ) * exp (-a * (n : ℝ)) := he
      _ ≤ (Nat.card {p : Classes.Primitive (sourceGroup s) //
          Classes.length (sourceGroup s) p ≤ (n : ℝ) + 1} : ℝ) * exp (-a * (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (exp_pos _).le
      _ ≤ C * exp ((n : ℝ) + 1) * exp (-a * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hb.2 (exp_pos _).le
      _ = (C * exp 1) * q ^ n := by
        dsimp [q]
        rw [← exp_nat_mul, mul_assoc, ← exp_add]
        rw [mul_assoc, ← exp_add]
        congr 1
        congr 1
        ring
  calc
    _ = ∑ n ∈ A.image bin, ∑ p ∈ A.filter (fun p => bin p = n),
        exp (-a * Classes.length (sourceGroup s) p) := by
      exact (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem bin hp) _).symm
    _ ≤ ∑ n ∈ A.image bin, (C * exp 1) * q ^ n := Finset.sum_le_sum (fun n _ => hbin n)
    _ ≤ ∑' n : ℕ, (C * exp 1) * q ^ n := hs.sum_le_tsum _ (fun _ _ => by positivity)
    _ = C * exp 1 / (1 - exp (1 - a)) := by
      rw [(summable_geometric_of_lt_one hq0 hq1).tsum_mul_left,
        tsum_geometric_of_lt_one hq0 hq1]
      dsimp [q]
      ring

/-- Absolute primitive mass at every nonnegative waist. The bound is
uniform in each neighbourhood furnished by the original count. -/
theorem source_primitive_exponential_mass (s₀ : ℝ≥0) (a : ℝ) (ha : 1 < a) :
    ∃ U : Set ℝ≥0, IsOpen U ∧ s₀ ∈ U ∧ ∃ M > (0 : ℝ), ∀ s ∈ U,
      Summable (fun p : Classes.Primitive (sourceGroup s) =>
        exp (-a * Classes.length (sourceGroup s) p)) ∧
      (∑' p : Classes.Primitive (sourceGroup s),
        exp (-a * Classes.length (sourceGroup s) p)) ≤ M := by
  obtain ⟨U,hU,hs₀,C,hC,hCount⟩ := uniform_original_primitive_count s₀
  refine ⟨U,hU,hs₀,C * exp 1 / (1 - exp (1 - a)),?_,?_⟩
  · exact div_pos (mul_pos hC (exp_pos _)) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith)))
  · intro s hs
    have hn (p : Classes.Primitive (sourceGroup s)) :
        0 ≤ exp (-a * Classes.length (sourceGroup s) p) := (exp_pos _).le
    have hSum := finite_exponential_sum s C a hC ha (hCount s hs)
    exact ⟨summable_of_sum_le hn hSum, Real.tsum_le_of_sum_le hn hSum⟩

/-- Each literal quotient has a positive lower bound on its primitive
periods, including at zero waist where the pinched class is parabolic. -/
theorem source_primitive_systole_pos (s : ℝ≥0) :
    ∃ l : ℝ, 0 < l ∧ ∀ p : Classes.Primitive (sourceGroup s), l ≤ Classes.length (sourceGroup s) p := by
  classical
  obtain ⟨U,_,hs,_,_,hCount⟩ := uniform_original_primitive_count s
  have hShort := (hCount s hs 1 zero_lt_one).1
  let L := insert 1 (hShort.toFinset.image (Classes.length (sourceGroup s)))
  have hL : L.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let l := L.min' hL
  have hLpos (x : ℝ) (hx : x ∈ L) : 0 < x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact zero_lt_one
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact Classes.length_pos _ p
  refine ⟨l,hLpos _ (Finset.min'_mem _ _),?_⟩
  intro p
  by_cases h : Classes.length (sourceGroup s) p ≤ 1
  · apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hShort.mem_toFinset.mpr h))
  · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (le_of_lt (lt_of_not_ge h))

/-- Uniform exponential decay of the contribution above a physical length
cutoff. The bound still applies to the literal zero-waist primitive set. -/
theorem source_primitive_exponential_tail (s₀ : ℝ≥0) (a b : ℝ)
    (hb : 1 < b) (hba : b ≤ a) :
    ∃ U : Set ℝ≥0, IsOpen U ∧ s₀ ∈ U ∧ ∃ M > (0 : ℝ), ∀ s ∈ U, ∀ T : ℝ,
      let f := fun p : Classes.Primitive (sourceGroup s) =>
        if T < Classes.length (sourceGroup s) p then
          exp (-a * Classes.length (sourceGroup s) p) else 0
      Summable f ∧ (∑' p, f p) ≤ exp (-(a - b) * T) * M := by
  obtain ⟨U,hU,hs₀,M,hM,hMass⟩ := source_primitive_exponential_mass s₀ b hb
  refine ⟨U,hU,hs₀,M,hM,?_⟩
  intro s hs T
  dsimp only
  let x := Classes.length (sourceGroup s)
  let f (p : Classes.Primitive (sourceGroup s)) :=
    if T < x p then exp (-a * x p) else 0
  let g (p : Classes.Primitive (sourceGroup s)) := exp (-(a - b) * T) * exp (-b * x p)
  have hg : Summable g := (hMass s hs).1.mul_left _
  have hNonneg (p : Classes.Primitive (sourceGroup s)) : 0 ≤ f p := by
    unfold f
    split_ifs <;> positivity
  have hDom (p : Classes.Primitive (sourceGroup s)) : f p ≤ g p := by
    dsimp only [f,g]
    by_cases h : T < x p
    · rw [if_pos h,← exp_add]
      apply exp_le_exp.mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr h.le)]
    · rw [if_neg h]
      exact (mul_pos (exp_pos _) (exp_pos _)).le
  have hf := hg.of_nonneg_of_le hNonneg hDom
  refine ⟨hf,(hf.tsum_le_tsum hDom hg).trans ?_⟩
  unfold g
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hMass s hs).2 (exp_pos _).le

end WP.V5.Spectral.SchulzeExact
