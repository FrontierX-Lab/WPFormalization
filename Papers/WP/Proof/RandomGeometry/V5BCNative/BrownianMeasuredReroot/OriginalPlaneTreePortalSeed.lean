import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalOuter

/-! A tested branch together with access to the low corner on its marked side. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {V : Type} {C : CyclicLabelledContour V} {a b E A T : ℕ}
  {l t r : Forest} {i : Fin 3} {x y d : ℤ} {right : Bool}
variable {p q s u B : ℕ} {H z w : ℤ} {v : Forest}

def Access (C : CyclicLabelledContour V) (E : ℕ) (right : Bool) (d : ℤ) (s u : ℕ)
    (a b A T : ℕ) (w : ℤ) : Prop :=
  a ≤ A ∧ A ≤ T ∧ T ≤ b ∧
  (∀ j, a ≤ j → j ≤ b → (if right then T ≤ j else j ≤ A) →
    d - s - 2 * u ≤ C.label (C.corner j)) ∧
  (∃ j, a ≤ j ∧ j ≤ b ∧ (if right then T ≤ j else j ≤ A) ∧
    C.label (C.corner j) ≤ d - 2 * s) ∧
  (∀ j k, a ≤ j → j ≤ A → T ≤ k → k ≤ b → C.corner j = C.corner k →
    C.label (C.corner j) < w → Exterior C E d (C.corner j)) ∧
  (∀ j k, A < j → j < T → a ≤ k → k ≤ b → C.corner j = C.corner k →
    C.label (C.corner j) < w → A < k ∧ k < T)

def Opening (C : CyclicLabelledContour V) (E : ℕ) (right : Bool) (d : ℤ)
    (s u B a b : ℕ) (y x : ℤ) : Prop :=
  ∃ (A T : ℕ) (w : ℤ) (v : Forest), screened B s u w v ∧
    Piece C A T (w + d) v ∧ Access C E right d s u a b A T (w + d) ∧
    (¬shelf y x → a < A ∧ T < b)

theorem deep.child (h : deep right z s x (segment right l i t r))
    (hx : z < x) (hl : 0 < floorLabel l x) : deep right z s (offspring x i) t := by
  intro p v hp hv he
  exact h ((i, side right l r, side right r l) :: p) v
    ⟨hx, by cases right <;> exact hl, hp⟩ hv (by rw [plug, he]; rfl)

theorem Plain.child (h : Plain right y (inside (Shell.hit y) y (32 * y)) (offspring x i) t)
    (hp : Piece C p q (offspring x i + d) t) (hy : 0 < y) (hu : (u : ℤ) = 64 * y)
    (hd : deep right z s (offspring x i) t) (hz : 0 ≤ z) (hzy : z ≤ y) :
    (∀ j, p ≤ j → j ≤ q → d - s - 2 * u ≤ C.label (C.corner j)) ∧
      ∃ j, p ≤ j ∧ j ≤ q ∧ C.label (C.corner j) ≤ d - 2 * s := by
  have ht := h.hit (fun _ ht => ht.1)
  obtain ⟨_, _, hv, _, _⟩ := h.extend
  have hh := hd.floor hz (hzy.trans hv.lower) ht
  constructor
  · intro j hj hj'
    have he := ((h.lower hy le_rfl).lookup hp hj hj').1
    omega
  obtain ⟨j, hj, hj', he⟩ := hp.low
  rw [floor_shift] at he
  exact ⟨j, hj, hj', by omega⟩

theorem Piece.outside (h : Piece C a b (x + d) t) (hl : 0 < floorLabel t x)
    {j : ℕ} (hj : a ≤ j) (hj' : j ≤ b) : d < C.label (C.corner j) := by
  have ht := h.bottom hj hj'
  rw [floor_shift] at ht
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
