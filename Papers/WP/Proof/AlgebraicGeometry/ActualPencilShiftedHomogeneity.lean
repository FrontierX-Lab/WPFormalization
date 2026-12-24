import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFibre
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The degree of a polynomial coefficient includes the weight of its generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

local notation "P" => MvPolynomial Bool R

def Shift (a n : ℕ) (p : P) : Prop := p.IsHomogeneous (n - a) ∧ (n < a → p = 0)

namespace Shift

variable {a b i j : ℕ} {p q r : MvPolynomial Bool R}

theorem zero (a n : ℕ) : Shift a n (0 : P) := ⟨isHomogeneous_zero _ _ _, fun _ => rfl⟩

theorem add (hp : Shift a i p) (hq : Shift a i q) : Shift a i (p + q) :=
  ⟨hp.1.add hq.1, fun h => by rw [hp.2 h, hq.2 h, add_zero]⟩

theorem coeff (hp : Shift a i p) (x : R) : Shift a i (C x * p) :=
  ⟨hp.1.C_mul _, fun h => by rw [hp.2 h, mul_zero]⟩

theorem sum {τ : Type} [Fintype τ] (z : τ → P) (h : ∀ k, Shift a i (z k)) :
    Shift a i (∑ k, z k) :=
  ⟨IsHomogeneous.sum _ _ _ fun k _ => (h k).1, fun h' => Finset.sum_eq_zero
    fun k _ => (h k).2 h'⟩

theorem triple {k : ℕ} (hp : Shift a i p) (hq : Shift b j q) (hr : Shift k (a + b) r) :
    Shift k (i + j) (p * q * r) := by
  by_cases ha : i < a
  · rw [hp.2 ha, zero_mul, zero_mul]
    exact zero _ _
  by_cases hb : j < b
  · rw [hq.2 hb, mul_zero, zero_mul]
    exact zero _ _
  by_cases hk : a + b < k
  · rw [hr.2 hk, mul_zero]
    exact zero _ _
  refine ⟨?_, by omega⟩
  convert (hp.1.mul hq.1).mul hr.1 using 1
  omega

theorem term (x : R) (z : ℕ) (h : a + z ≤ i) :
    Shift a i (C x * X false ^ z * X true ^ (i - (a + z))) := by
  refine ⟨?_, by omega⟩
  convert ((isHomogeneous_C Bool x).mul ((isHomogeneous_X R false).pow z)).mul
    ((isHomogeneous_X R true).pow (i - (a + z))) using 1
  simp only [one_mul, zero_add]
  omega

end Shift

theorem entry_shift [Fintype ι] [DecidableEq ι] (c : Table d R) (i j k : ι) :
    Shift (d k) (d i + d j) (entry c i j k) := by
  apply Shift.sum
  intro z
  split
  · next he =>
      subst k
      exact Shift.term _ _ z.property
  · exact Shift.zero _ _

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
