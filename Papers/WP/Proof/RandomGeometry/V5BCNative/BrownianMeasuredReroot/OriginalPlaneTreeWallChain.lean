import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWidthPositive

/-! A prescribed family of side trees along the first ancestral line reaching
a deep level. The level list is ordered from the root toward the first hit. -/

set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def graft : Forest → Fin 3 → Forest → Forest → Forest
  | .nil, i, t, r => .node i t r
  | .node j u v, i, t, r => .node j u (graft v i t r)

def band (K R : ℕ) : ℤ := 16 * K * R

def safe (K R : ℕ) (x : ℤ) (t : Forest) := -((K : ℤ) * R) < floorLabel t x

def legal (K R : ℕ) (p : ℤ) := -3 * band K R ≤ p ∧ p ≤ band K R

inductive Chain (K R : ℕ) (D : ℤ) : List ℤ → ℤ → Forest → Prop
  | base {x : ℤ} {t : Forest} (h : floorLabel t x ≤ -D) :
      Chain K R D [] x t
  | idle {p x : ℤ} {ps : List ℤ} {l t r : Forest} {i : Fin 3}
      (hx : 3 * band K R < x ∧ x < 5 * band K R)
      (hl : safe K R x l) (hr : safe K R x r)
      (h : Chain K R D (p :: ps) (offspring x i) t) :
      Chain K R D (p :: ps) x (graft l i t r)
  | step {p x : ℤ} {ps : List ℤ} {l t r : Forest} {i : Fin 3}
      (hx : 3 * band K R < x ∧ x < 5 * band K R)
      (hl : safe K R x l) (hr : wall K R (x - p) r)
      (h : Chain K R D ps (offspring x i) t) :
      Chain K R D (p :: ps) x (graft l i t r)

inductive Ascent (K R : ℕ) (D : ℤ) (ps : List ℤ) : ℤ → Forest → Prop
  | base {t : Forest} (h : Chain K R D ps (4 * band K R) t) :
      Ascent K R D ps (4 * band K R) t
  | step {x : ℤ} {l t r : Forest} {i : Fin 3}
      (hx : -((K : ℤ) * R / 2) < x ∧ x < 4 * band K R)
      (hl : safe K R x l) (hr : safe K R x r)
      (h : Ascent K R D ps (offspring x i) t) :
      Ascent K R D ps x (graft l i t r)

theorem graft_floor (l : Forest) (i : Fin 3) (t r : Forest) (x : ℤ) :
    floorLabel (graft l i t r) x =
      min (floorLabel l x) (min (floorLabel t (offspring x i)) (floorLabel r x)) := by
  induction l with
  | nil =>
    rw [graft, floorLabel, floorLabel, min_eq_right
      ((min_le_right _ _).trans (floor_le _ _))]
  | node j u v _ hv =>
    rw [graft, floorLabel, floorLabel, hv, min_assoc]

theorem Chain.hits {K R : ℕ} {D x : ℤ} {ps : List ℤ} {t : Forest}
    (h : Chain K R D ps x t) : floorLabel t x ≤ -D := by
  induction h with
  | base h => exact h
  | idle _ _ _ _ ih | step _ _ _ _ ih =>
    rw [graft_floor]
    exact (min_le_of_right_le (min_le_of_left_le ih))

theorem Ascent.hits {K R : ℕ} {D x : ℤ} {ps : List ℤ} {t : Forest}
    (h : Ascent K R D ps x t) : floorLabel t x ≤ -D := by
  induction h with
  | base h => exact h.hits
  | step _ _ _ _ ih =>
    rw [graft_floor]
    exact (min_le_of_right_le (min_le_of_left_le ih))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
