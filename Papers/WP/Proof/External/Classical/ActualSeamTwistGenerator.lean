import Papers.WP.Proof.External.Classical.ActualMarkedSeamQuotient

/-! The integer sheets of a seam stabilizer are forced by a single
positive twist and the finite ineffective subgroup. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.GenuineChildCut

open MeasureTheory

variable {K X : Type*} [Group K] [MulAction K X] {H : Subgroup K}
    {f : X → ℝ × ℝ} {T : H}

theorem seam_twist_zpow (step : ∀ x : X, f (T • x) = ((f x).1, (f x).2 + (f x).1))
    (x : X) (n : ℤ) : f (T ^ n • x) = ((f x).1, (f x).2 + n * (f x).1) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, mul_smul, step, ih]
    simp only [Int.cast_add, Int.cast_one, Prod.mk.injEq, true_and]
    ring
  | pred n ih =>
    have e := step (T ^ (-(n : ℤ) - 1) • x)
    have hz := zpow_add T 1 (-(n : ℤ) - 1)
    rw [show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by omega, zpow_one] at hz
    rw [← mul_smul, ← hz] at e
    rw [ih] at e
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    simp only at h₁ h₂
    apply Prod.ext
    · exact h₁.symm
    · simp only [Int.cast_sub, Int.cast_one]
      rw [← h₁] at h₂
      linarith

variable [MeasurableSpace X] [Nonempty X] {μ : Measure X} {m : ℕ}

/-- No uniqueness or choice of representatives for the decomposition
into a twist and a kernel element is required. -/
def seamChart_of_generator (hf : MeasurePreserving f μ positiveSeamPlane)
    (hp : ∀ x, 0 < (f x).1) (T : H)
    (step : ∀ x : X, f (T • x) = ((f x).1, (f x).2 + (f x).1))
    (r : Fin m → H) (inj : Function.Injective r) (fixes : ∀ i (x : X), r i • x = x)
    (gen : ∀ h : H, ∃ i n, T ^ (n : ℤ) * r i = h) : SeamChart μ H m := by
  let F : Fin m × ℤ → H := fun p => T ^ p.2 * r p.1
  have hF (x : X) (p : Fin m × ℤ) :
      f (F p • x) = ((f x).1, (f x).2 + p.2 * (f x).1) := by
    dsimp only [F]
    rw [mul_smul, fixes, seam_twist_zpow step]
  have bij : Function.Bijective F := by
    constructor
    · intro u v e
      obtain ⟨x⟩ := ‹Nonempty X›
      have h := (hF x u).symm.trans ((congrArg (fun k : H => f (k • x)) e).trans (hF x v))
      have hn : u.2 = v.2 := by
        have hh := mul_right_cancel₀ (hp x).ne' (add_left_cancel (Prod.mk.inj h).2)
        exact_mod_cast hh
      apply Prod.ext _ hn
      apply inj
      change T ^ u.2 * r u.1 = T ^ v.2 * r v.1 at e
      rw [hn] at e
      exact mul_left_cancel e
    · intro h
      obtain ⟨i, n, he⟩ := gen h
      exact ⟨(i, n), he⟩
  exact ⟨f, hf, hp, Equiv.ofBijective F bij, fun x _ => (f x).2,
    fun x i n => hF x (i, n)⟩

end WP.V5.GenuineChildCut
