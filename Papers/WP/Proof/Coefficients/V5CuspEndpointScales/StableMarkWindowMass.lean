import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.ShiftedStableMarkMass

/-! Uniform positive point masses in a bounded Gaussian window for the
actual stable marked components of the classified convolution. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.Analysis WP.RandomGeometry
open scoped Topology

/-- The actual marked component gives a uniform positive point-mass lower
bound throughout each fixed window in units of its saddle width. The
threshold is common to all stable genera and all subcritical tilts. -/
theorem actual_stable_marked_local_mass_ge_on_window (P : PsiTheory)
    (p : ℕ) (hp : 1 ≤ p) (R : ℝ) (hR : 0 ≤ R) :
    ∃ b M : ℝ, 0 < b ∧ 0 < M ∧ ∀ (g : ℕ) (x : ℝ), x ∈ Ioo (0:ℝ) xCritical →
      let H := (complexity g p:ℝ)
      let μ := H*Psi x
      let σ := Real.sqrt (H*euler Psi x)
      M ≤ min H μ → ∀ j : ℕ, |((j:ℝ)-μ)/σ| ≤ R → b ≤ σ*cuspMass P g p j x := by
  obtain ⟨C,κ,M,hC,hκ,hM,hLocal⟩ := quantitative_cusp_local P p hp
  let B := Real.exp (-R^2/2)/Real.sqrt (2*Real.pi)
  have hB : 0 < B := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hErr : Tendsto (fun t : ℝ => C*t^(-κ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hκ).const_mul C
  obtain ⟨M',hM'⟩ := eventually_atTop.mp
    (hErr.eventually (eventually_lt_nhds (show 0 < B/2 by positivity)))
  refine ⟨B/2,max M M',by positivity,lt_of_lt_of_le hM (le_max_left _ _),?_⟩
  intro g x hx H μ σ hS j hJ
  have hA : 0 < σ := Real.sqrt_pos.mpr (mul_pos
    (hM.trans_le ((le_max_left _ _).trans (hS.trans (min_le_left _ _))))
    (mul_pos hx.1 (Psi_deriv_pos_interior _ ⟨hx.1.le,hx.2⟩)))
  let z := ((j:ℝ)-μ)/σ
  have hSquare : z^2 ≤ R^2 := by
    have h := mul_le_mul hJ hJ (abs_nonneg z) hR
    simpa only [←sq, sq_abs] using h
  have hGauss : B ≤ Real.exp (-z^2/2)/Real.sqrt (2*Real.pi) := by
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (Real.sqrt_nonneg _)
  have hLL := hLocal g x hx ((le_max_left _ _).trans hS) (j:ℤ)
  have hCompare : |σ*cuspMass P g p j x-Real.exp (-z^2/2)/Real.sqrt (2*Real.pi)| ≤
      C*(min H μ)^(-κ) := by
    simpa only [Int.natCast_nonneg,ite_true,Int.toNat_natCast,Int.cast_natCast,
      H,μ,σ,z,div_pow,Real.rpow_eq_pow,neg_div,div_div,mul_comm (2:ℝ)] using hLL
  have hSmall := hM' _ ((le_max_right _ _).trans hS)
  have hLower := (abs_le.mp hCompare).1
  linarith

/-- A single marked component places a fixed positive fraction of its
actual tilted mass in the integer band starting at the floor of its
model center and extending one width. -/
theorem actual_stable_marked_integer_band_mass_ge (P : PsiTheory)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ b M : ℝ, 0 < b ∧ 0 < M ∧ ∀ (g : ℕ) (x : ℝ), x ∈ Ioo (0:ℝ) xCritical →
      let H := (complexity g p:ℝ)
      let μ := H*Psi x
      let σ := Real.sqrt (H*euler Psi x)
      M ≤ min H μ → 1 ≤ σ →
        b ≤ ∑ i ∈ Finset.range (⌊σ⌋₊+1), cuspMass P g p (⌊μ⌋₊+i) x := by
  obtain ⟨b,M,hb,hM,hLocal⟩ := actual_stable_marked_local_mass_ge_on_window P p hp 1 zero_le_one
  refine ⟨b,M,hb,hM,?_⟩
  intro g x hx H μ σ hSize hWidth
  have hμ : 0 ≤ μ := hM.le.trans (hSize.trans (min_le_right _ _))
  have hσ : 0 < σ := zero_lt_one.trans_le hWidth
  let N := ⌊σ⌋₊+1
  have hN : σ ≤ (N:ℝ) := by
    dsimp only [N]
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one σ).le
  have hi (i : ℕ) (hi : i ∈ Finset.range N) :
      b/σ ≤ cuspMass P g p (⌊μ⌋₊+i) x := by
    have hic : (i:ℝ) ≤ σ := (by exact_mod_cast
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) : (i:ℝ) ≤ ⌊σ⌋₊).trans (Nat.floor_le hσ.le)
    have hlo : -σ ≤ ((⌊μ⌋₊+i:ℕ):ℝ)-μ := by
      have h := Nat.lt_floor_add_one μ
      rw [Nat.cast_add]
      have h0 : (0:ℝ) ≤ i := by positivity
      linarith
    have hhi : ((⌊μ⌋₊+i:ℕ):ℝ)-μ ≤ σ := by
      rw [Nat.cast_add]
      linarith [Nat.floor_le hμ]
    have hJ : |(((⌊μ⌋₊+i:ℕ):ℝ)-μ)/σ| ≤ 1 := by
      rw [abs_div,abs_of_pos hσ]
      exact (div_le_iff₀ hσ).mpr (by rw [one_mul]; exact abs_le.mpr ⟨hlo,hhi⟩)
    apply (div_le_iff₀ hσ).mpr
    rw [mul_comm]
    exact hLocal g x hx hSize _ hJ
  change b ≤ ∑ i ∈ Finset.range N, cuspMass P g p (⌊μ⌋₊+i) x
  calc
    b = σ*(b/σ) := by rw [mul_comm σ,div_mul_cancel₀ _ hσ.ne']
    _ ≤ (N:ℝ)*(b/σ) := mul_le_mul_of_nonneg_right hN (div_nonneg hb.le hσ.le)
    _ = ∑ _ ∈ Finset.range N, b/σ := by simp
    _ ≤ _ := Finset.sum_le_sum hi

end WP.V5.Stage1.CuspEndpoint
