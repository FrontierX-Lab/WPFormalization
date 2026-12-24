import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLoopDart

/-! The signed edge count of a loop has zero divergence. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {l : List (Dart n)} {x y : Option V}

def current : List (Dart n) → Dart n → ℝ
  | [], _ => 0
  | d :: r, u => ((if u = d then 1 else 0) - (if u = dartFlip d then 1 else 0)) + current r u

theorem current_flip (l : List (Dart n)) (d : Dart n) :
    current l (dartFlip d) = -current l d := by
  induction l with
  | nil => simp [current]
  | cons u l ih =>
    have he : dartFlip d = u ↔ d = dartFlip u := by
      rw [← (dartFlip : Equiv.Perm (Dart n)).injective.eq_iff (a := d), flip_flip]
    simp only [current, he, Equiv.apply_eq_iff_eq, ih]
    ring

theorem Route.pairing (h : Route c l x y) (f : Option V → ℝ) :
    (∑ d, f (c.dartVertex d) * current l d) = f x - f y := by
  induction l generalizing x with
  | nil => rw [Route] at h; simp [current, h]
  | cons d l ih =>
    rw [Route] at h
    simp only [current, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ih h.2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h.1]
    ring

theorem Route.closed (h : Route c l x x) : Flux.closed c (current l) := by
  exact ⟨current_flip l, fun f => (h.pairing f).trans (sub_self _)⟩

theorem current_support {d : Dart n} (hd : current l d ≠ 0) : d ∈ l ∨ dartFlip d ∈ l := by
  induction l with
  | nil => exact (hd rfl).elim
  | cons u l ih =>
    by_cases he : d = u
    · exact Or.inl (List.mem_cons.mpr (Or.inl he))
    by_cases hf : d = dartFlip u
    · exact Or.inr (List.mem_cons.mpr (Or.inl (by rw [hf, flip_flip])))
    simp only [current, he, hf, ↓reduceIte, sub_zero, zero_add] at hd
    exact (ih hd).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
