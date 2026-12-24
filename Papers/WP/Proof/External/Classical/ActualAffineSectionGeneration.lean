import Papers.WP.Proof.External.Classical.ActualOnePointNefFromCartierFlags

/-! Homogenizing every polynomial in the coordinates of a single affine chart. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations.NativeCuts

variable {R : Type} [CommRing R] (V : ℕ → AddSubgroup R)
    (mono : ∀ n, V n ≤ V (n + 1))

include mono in
/-- Degree-one coordinates generating the affine ring imply representability
of every affine element in some power. Only finitely many degrees are used
for any fixed element. -/
theorem homogenize_affine_ring (G : Set R) (hG : Subring.closure G = ⊤)
    (one : (1 : R) ∈ V 0) (mul : ∀ r ∈ G, ∀ n, ∀ x ∈ V n, r * x ∈ V (n + 1)) (z : R) :
    ∃ n, z ∈ V n := by
  have hm : Monotone V := monotone_nat_of_le_succ mono
  have hg (r : R) (hr : r ∈ Subring.closure G) (n : ℕ) (x : R) (hx : x ∈ V n) :
      ∃ m, r * x ∈ V m := by
    induction hr using Subring.closure_induction generalizing n x with
    | mem r hr => exact ⟨n + 1, mul r hr n x hx⟩
    | zero => exact ⟨0, by rw [zero_mul]; exact (V 0).zero_mem⟩
    | one => exact ⟨n, by rw [one_mul]; exact hx⟩
    | add a b _ _ ha hb =>
      obtain ⟨i, hi⟩ := ha n x hx
      obtain ⟨j, hj⟩ := hb n x hx
      rw [add_mul]
      exact ⟨max i j, (V _).add_mem (hm (le_max_left _ _) hi) (hm (le_max_right _ _) hj)⟩
    | neg a _ ha =>
      obtain ⟨m, hm'⟩ := ha n x hx
      rw [neg_mul]
      exact ⟨m, (V m).neg_mem hm'⟩
    | mul a b _ _ ha hb =>
      obtain ⟨m, h⟩ := hb n x hx
      rw [mul_assoc]
      exact ha m _ h
  simpa only [mul_one] using hg z (by rw [hG]; trivial) 0 1 one

/-- A single degree suffices after mapping to a finite-dimensional quotient. -/
theorem finite_degree_of_exhaustion {K Z : Type} [Field K] [AddCommGroup Z] [Module K Z]
    [Module.Finite K Z] (U : ℕ → Submodule K Z) (hu : ∀ n, U n ≤ U (n + 1))
    (h : ∀ z, ∃ n, z ∈ U n) : ∃ n, U n = ⊤ := by
  have hm : Monotone U := monotone_nat_of_le_succ hu
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := K) (M := Z))
  choose n hn using h
  refine ⟨s.sup n, top_unique ?_⟩
  rw [← hs, Submodule.span_le]
  intro z hz
  exact hm (Finset.le_sup (f := n) (show z ∈ s from hz)) (hn z)

end WP.NefFoundations.NativeCuts
