import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSlopeRead

/-! Separating the number of large exponents by a variable direction in the two-variable kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope

open Universal

open Polynomial

local notation "T" => Polynomial.X

/-- The number of insertions above degree two. -/
def excess (d : List ℤ) := (d.filter fun i => 3 ≤ i).length

theorem excess_cons (i : ℤ) (d : List ℤ) :
    excess (i::d) = (if 3 ≤ i then 1 else 0) + excess d := by
  by_cases hi : 3 ≤ i <;> simp [excess,hi,add_comm]

def ray : Double →+* Double :=
  eval₂RingHom (eval₂RingHom (C.comp C) ((1 - C T) * T)) T

theorem ray_const (a : ℝ) : ray (C (C a)) = C (C a) := by
  simp [ray]

theorem ray_x : ray (C T) = (1 - C T) * T := by simp [ray]

theorem ray_y : ray T = T := by simp [ray]

theorem product_zero (p q : Double) :
    (p*q).coeff 0 = p.coeff 0 * q.coeff 0 := by simp [coeff_mul]

theorem ray_kernel (i : ℕ) :
    ∃ p : Double, ray (kernel i) = p * T ∧
      p.coeff 0 = C (amplitude i) * T ^ (if i = 0 then 0 else 1 : ℕ) := by
  induction i using Nat.twoStepInduction with
  | zero => exact ⟨1,by rw [kernel,ray_y,one_mul],by simp [amplitude]⟩
  | one =>
    refine ⟨-(C T : Double),?_,?_⟩
    · rw [kernel,map_sub,ray_x,ray_y]
      ring
    simp [amplitude]
  | more i ih jh =>
    obtain ⟨p,hp,_⟩ := ih
    obtain ⟨q,hq,ha⟩ := jh
    refine ⟨-((1 - C T) * T) * p - ((i+2 : ℕ) : Double) * q,?_,?_⟩
    · rw [kernel,map_sub,map_mul,map_neg,ray_x,map_mul,map_natCast,hp,hq]
      ring
    rw [coeff_sub,product_zero,product_zero,coeff_neg,product_zero,ha,amplitude_succ (i+1)]
    simp
    ring

def magnitude (d : List ℕ) : ℝ := (d.map fun i => amplitude (i-2)).prod

theorem magnitude_ne (d : List ℕ) : magnitude d ≠ 0 := by
  induction d with
  | nil => simp [magnitude]
  | cons i d ih =>
    rw [show magnitude (i::d) = amplitude (i-2) * magnitude d from by simp [magnitude]]
    exact mul_ne_zero (amplitude_ne _) ih

theorem ray_symbols (d : List ℕ) :
    ∃ p : Double, ray (symbols d) = p * T ^ d.length ∧
      p.coeff 0 = C (magnitude d) * T ^ excess (d.map Int.ofNat) := by
  induction d with
  | nil => exact ⟨1,by simp [symbols],by simp [excess,magnitude]⟩
  | cons i d ih =>
    obtain ⟨p,hp,hp'⟩ := ray_kernel (i-2)
    obtain ⟨q,hq,hq'⟩ := ih
    refine ⟨p*q,?_,?_⟩
    · rw [symbols_cons,map_mul,hp,hq,List.length_cons,pow_succ]
      ring
    have he : (if i - 2 = 0 then 0 else 1 : ℕ) =
        (if 3 ≤ Int.ofNat i then 1 else 0) := by
      simp only [Int.ofNat_eq_natCast]
      split_ifs <;> omega
    rw [product_zero,hp',hq',he,List.map_cons,excess_cons,pow_add,
      show magnitude (i::d) = amplitude (i-2) * magnitude d from by simp [magnitude],map_mul]
    ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Slope
