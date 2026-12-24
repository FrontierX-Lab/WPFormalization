import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerShape

/-! The first derivative along the second variable isolates the largest insertion. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope

open Universal PowerSeries

local notation "t" => PowerSeries.X

abbrev Double := Polynomial (Polynomial ℝ)

def diff (p : Double) := evalXY (Polynomial.derivative p)

theorem diff_mul (p q : Double) :
    diff (p * q) = diff p * evalXY q + evalXY p * diff q := by
  rw [diff,Polynomial.derivative_mul,map_add,map_mul,map_mul,diff,diff]

theorem diff_kernel (i : ℕ) : constantCoeff (diff (kernel i)) = amplitude i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [diff,kernel,amplitude]
  | one => simp [diff,kernel,amplitude]
  | more i _ ih =>
    have hx : diff (Polynomial.C Polynomial.X) = 0 := by simp [diff]
    have hn : diff ((i+2 : ℕ) : Double) = 0 := by simp [diff]
    have hm (p q : Double) : diff (p - q) = diff p - diff q :=
      by rw [diff,map_sub,map_sub,diff,diff]
    have hk (p : Double) : diff (-p) = -diff p := by rw [diff,map_neg,map_neg,diff]
    rw [kernel,hm,diff_mul,diff_mul,hk,hx,hn,map_neg,evalXY_C_X,map_natCast,
      amplitude_succ (i+1)]
    simp only [map_sub,map_mul,map_zero,map_natCast,map_add,map_neg,constantCoeff_X,ih]
    ring

def symbols (d : List ℕ) : Double :=
  (d.map (fun i => kernel (i-2))).prod

def weight (d : List ℕ) := (d.map fun i => i - 1).sum

theorem weight_cons (i : ℕ) (d : List ℕ) : weight (i::d) = i - 1 + weight d := by
  simp [weight]

theorem symbols_cons (i : ℕ) (d : List ℕ) :
    symbols (i::d) = kernel (i-2) * symbols d := by simp [symbols]

theorem weight_sum (d : List ℕ) (hd : ∀ i ∈ d, 2 ≤ i) : weight d + d.length = d.sum := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    have hi := hd i List.mem_cons_self
    have h := ih (fun a ha => hd a (List.mem_cons_of_mem i ha))
    rw [weight_cons,List.length_cons,List.sum_cons]
    omega

theorem direct (i : ℕ) (hi : 2 ≤ i) :
    (t : PowerSeries ℝ) ^ (i - 1) ∣ evalXY (kernel (i-2)) := by
  rw [eval_kernel,scaled,show i-2+1 = i - 1 by omega]
  exact dvd_mul_right _ _

theorem product_order (d : List ℕ) (hd : ∀ i ∈ d, 2 ≤ i) :
    (t : PowerSeries ℝ) ^ weight d ∣ evalXY (symbols d) := by
  induction d with
  | nil => simp [weight]
  | cons i d ih =>
    rw [symbols_cons,map_mul,weight_cons,pow_add]
    exact mul_dvd_mul (direct i (hd i List.mem_cons_self))
      (ih (fun j hj => hd j (List.mem_cons_of_mem i hj)))

theorem derivative_order (d : List ℕ) (c : ℕ)
    (hd : ∀ i ∈ d, 2 ≤ i ∧ i - 1 ≤ c) :
    (t : PowerSeries ℝ) ^ (weight d - c) ∣ diff (symbols d) := by
  induction d with
  | nil => simp [weight]
  | cons i d ih =>
    have hi := hd i List.mem_cons_self
    have h := fun j hj => hd j (List.mem_cons_of_mem i hj)
    rw [symbols_cons,diff_mul,weight_cons]
    apply dvd_add
    · apply dvd_mul_of_dvd_right
      apply dvd_trans (pow_dvd_pow _ (show i - 1 + weight d - c ≤ weight d by omega))
      exact product_order d fun j hj => (h j hj).1
    apply dvd_trans (pow_dvd_pow _ (show i - 1 + weight d - c ≤ i - 1 + (weight d - c) by omega))
    rw [pow_add]
    exact mul_dvd_mul (direct i hi.1) (ih h)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope
