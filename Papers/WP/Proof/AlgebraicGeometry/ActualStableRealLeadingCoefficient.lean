import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOddVolume

/-! Positive-length samples determine the divided-power coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Polynomial

private def sampling : ℝ[X] →ₗ[ℝ] (Set.Ioi (0 : ℝ) → ℝ) where
  toFun p x := p.eval x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem sampling_inj : LinearMap.ker sampling = ⊥ := by
  refine LinearMap.ker_eq_bot.mpr fun p q h => Polynomial.eq_of_infinite_eval_eq _ _ ?_
  exact (Set.Ioi_infinite (0 : ℝ)).mono fun x hx => congrFun h ⟨x, hx⟩

local notation "posR" => Set.Ioi (0 : ℝ)

def pick (k : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ((2 * k + 1).factorial : ℝ) *
    (sampling.leftInverse (fun y : posR => f y)).coeff (2 * k + 1)
  map_add' f g := by
    change _ * (sampling.leftInverse ((fun y : posR => f y) + fun y : posR => g y)).coeff _ = _
    rw [map_add sampling.leftInverse, Polynomial.coeff_add, mul_add]
  map_smul' r f := by
    change _ * (sampling.leftInverse (r • fun y : posR => f y)).coeff _ = _
    rw [map_smul sampling.leftInverse, Polynomial.coeff_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    ring

theorem pick_congr (k : ℕ) {f g : ℝ → ℝ} (h : ∀ x, 0 < x → f x = g x) :
    pick k f = pick k g := by
  have H : (fun x : Set.Ioi (0 : ℝ) => f x) = (fun x : posR => g x) :=
    funext fun x => h x x.property
  simp only [pick, LinearMap.coe_mk, AddHom.coe_mk, H]

theorem pick_eval (k : ℕ) (p : ℝ[X]) :
    pick k (fun x => p.eval x) = (2 * k + 1).factorial * p.coeff (2 * k + 1) := by
  change _ * (sampling.leftInverse (sampling p)).coeff _ = _
  rw [LinearMap.leftInverse_apply_of_inj sampling_inj]

theorem pick_const (k : ℕ) (r : ℝ) (f : ℝ → ℝ) :
    pick k (fun x => r * f x) = r * pick k f :=
  (pick k).map_smul r f

theorem pick_factor (k : ℕ) (r : ℝ) (f : ℝ → ℝ) :
    pick k (fun x => f x * r) = pick k f * r := by
  simp only [mul_comm _ r, pick_const]

theorem pick_D (k j : ℕ) : pick k (D j) = if j = k then 1 else 0 := by
  let p : ℝ[X] := Polynomial.X ^ (2 * j + 1) *
    Polynomial.C ((↑(2 * j + 1).factorial : ℝ)⁻¹)
  have H : D j = (fun x => p.eval x) := by
    funext x
    simpa [D, p, div_eq_mul_inv] using
      mul_comm (x ^ (2 * j + 1)) ((↑(2 * j + 1).factorial : ℝ)⁻¹)
  rw [H, pick_eval]
  simp only [p, coeff_mul_C, coeff_X_pow]
  by_cases e : j = k
  · subst j
    simp [Nat.factorial_ne_zero]
  · simp [e, Ne.symm e]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
