import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRecordSite

/-! Below the starting level an anchored cut cannot be crossed backwards.
Removing the first edge lowers the admissible level by one. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b A d N : ℕ} {s t : ℕ → ℕ} {x cap : ℤ} {u : Forest} {q : Site} {locked : Bool}

def Travel (c : CyclicLabelledContour V) (E a b : ℕ) (cap : ℤ)
    (N : ℕ) (s t : ℕ → ℕ) : Prop :=
  Slide c E N s t ∧ InStrip a b N s t ∧
    c.label (c.corner (s N)) = 0 ∧ c.label (c.corner (s 0)) ≤ cap + 1

def Entry (A : ℕ) (u : Forest) (x : ℤ) (locked : Bool) (v : ℕ) : Prop :=
  v < A ∨ locked = false ∧ AtSite A u x v ([], x)

def Endpoint (c : CyclicLabelledContour V) (E a b A : ℕ)
    (u : Forest) (x : ℤ) (locked : Bool) (q : Site) : Prop :=
  ∃ (cap : ℤ) (N : ℕ) (s t : ℕ → ℕ), cap < x ∧
    Region c a b cap A u x ∧ Travel c E a b cap N s t ∧
    Entry A u x locked (t 0) ∧ AtSite A u x (t N) q

theorem Travel.finish (h : Travel c E a b cap N s t) : c.label (c.corner (t N)) = 0 :=
  (congrArg c.label (h.1.1 N le_rfl).2.2).symm.trans h.2.2.1

theorem Travel.bound (h : Travel c E a b cap N s t) {j : ℕ} (hj : j ≤ N) (hj' : 0 < j) :
    c.label (c.corner (s j)) ≤ cap := by
  have := h.1.label hj
  have := h.2.2.2
  omega

theorem Travel.before (h : Travel c E a b cap N s t) (hr : Anchor c a b cap d)
    (ht : t N < d) {j : ℕ} (hj : j ≤ N) : t j < d := by
  induction hj using Nat.decreasingInduction with
  | self => exact ht
  | of_succ j hj ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2.1 (j + 1) hj
    have h₅ := (h.1.1 _ hj).2.2
    exact (h.1.2 j hj).1.trans ((hr _ _ h₁ h₂ h₃ h₄ h₅ (h.bound hj (by omega))).mpr ih)

theorem Travel.tail (h : Travel c E a b cap (N + 1) s t) :
    Travel c E a b (cap - 1) N (fun j => s (j + 1)) (fun j => t (j + 1)) := by
  refine ⟨⟨fun j hj => h.1.1 _ (by omega), fun j hj => h.1.2 (j + 1) (by omega)⟩,
    fun j hj => h.2.1 _ (by omega), h.2.2.1, ?_⟩
  have hh := h.bound (show 1 ≤ N + 1 by omega) (by omega)
  simpa using hh

theorem Endpoint.level (h : Endpoint c E a b A u x locked q) :
    0 ≤ x ∧ q.2 = 0 ∧ (x = 0 → q = ([], 0)) := by
  obtain ⟨p, n, s, t, hp, hr, hs, he, ht⟩ := h
  have hq := (ht.label hr.2.2.1).symm.trans hs.finish
  have h₀ := hs.1.label (le_refl n)
  have h₁ := hs.2.2.1
  have h₂ := hs.2.2.2
  refine ⟨by omega, hq, ?_⟩
  intro hx
  have hn : n = 0 := by omega
  subst n x
  rcases he with hv | ⟨_, hv⟩
  · exact (hv.not_ge ht.bounds.1).elim
  exact ht.unique hv

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
