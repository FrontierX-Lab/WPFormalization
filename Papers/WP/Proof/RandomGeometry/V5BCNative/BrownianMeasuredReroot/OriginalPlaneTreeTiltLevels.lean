import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTiltDepth

/-! Enumerate each tree vertex once. A node contributes the child with its
descendants and the residual tree at the old root. Each leaf of the binary
encoding accounts for one plane vertex. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

def floorLabel : Forest → ℤ → ℤ
  | .nil, x => x
  | .node m l r, x => min (floorLabel l (offspring x m)) (floorLabel r x)

def low : Forest → ℤ → ℤ → ℕ
  | .nil, x, y => if x ≤ y then 1 else 0
  | .node m l r, x, y => low l (offspring x m) y + low r x y

def occupancy (t : Forest) (R : ℕ) := low t 0 (floorLabel t 0 + R)

theorem floor_le (t : Forest) (x : ℤ) : floorLabel t x ≤ x := by
  induction t with
  | nil => exact le_rfl
  | node m l r _ h => exact (min_le_right _ _).trans h

theorem low_root (t : Forest) {x y : ℤ} (h : x ≤ y) : 1 ≤ low t x y := by
  induction t with
  | nil => exact (ite_eq_left h).symm.le
  | node m l r _ h => exact h.trans (Nat.le_add_left _ _)

theorem floor_shift (t : Forest) (x k : ℤ) : floorLabel t (x + k) = floorLabel t x + k := by
  induction t generalizing x with
  | nil => rfl
  | node m l r hl hr =>
    have h : offspring (x + k) m = offspring x m + k := by unfold offspring; omega
    rw [floorLabel, floorLabel, h, hl, hr, min_add_add_right]

theorem low_shift (t : Forest) (x y k : ℤ) :
    low t (x + k) (y + k) = low t x y := by
  induction t generalizing x with
  | nil => simp [low]
  | node m l r hl hr =>
    have h : offspring (x + k) m = offspring x m + k := by unfold offspring; omega
    rw [low, low, h, hl, hr]

theorem low_mono (t : Forest) (x : ℤ) {y v : ℤ} (h : y ≤ v) : low t x y ≤ low t x v := by
  induction t generalizing x with
  | nil => unfold low; split_ifs <;> omega
  | node m l r hl hr => exact Nat.add_le_add (hl _) (hr _)

theorem mass_exact (R : ℕ) (t : Forest) (x : ℤ) (hx : 0 ≤ floorLabel t x) :
    mass atom t x = 1 / 12 ^ t.numNodes ∧
    mass (tilt R) t x = weight R ^ low t x R / 12 ^ t.numNodes := by
  induction t generalizing x with
  | nil =>
    change 0 ≤ x at hx
    simp only [mass, atom, tilt, low, ite_eq_left hx, BinaryTree.numNodes]
    split <;> simp
  | node m l r hl hr =>
    rw [floorLabel, le_min_iff] at hx
    obtain ⟨a, b⟩ := hl _ hx.1
    obtain ⟨c, d⟩ := hr _ hx.2
    simp only [mass, a, b, c, d, BinaryTree.numNodes, low, pow_succ, pow_add]
    constructor <;> ring

def gain (t : Forest) (R : ℕ) : ℝ :=
  (weight (3 * R) ^ occupancy t R - 1) / 12 ^ t.numNodes

def start (t : Forest) (R : ℕ) := (-floorLabel t 0).toNat + R

theorem gain_le (t : Forest) (R x : ℕ) (h : x ∈ Finset.Icc (start t R) (start t R + R)) :
    gain t R ≤ mass (tilt (3 * R)) t x - mass atom t x := by
  rw [Finset.mem_Icc] at h
  unfold start at h
  have hm := floor_le t 0
  have hf : 0 ≤ floorLabel t x := by
    simpa only [zero_add] using (show 0 ≤ floorLabel t (0 + x) by rw [floor_shift]; omega)
  have hl : occupancy t R ≤ low t x (↑(3 * R : ℕ)) := by
    unfold occupancy
    rw [← low_shift t 0 _ x, zero_add]
    apply low_mono
    omega
  rw [gain, (mass_exact _ _ _ hf).2, (mass_exact (3 * R) _ _ hf).1, ← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_right₀
    (weight_ge _) hl) _) (by positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
