import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPolynomialIntervals

/-! The trace cokernel has dimension twice the total weight of the pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {K ι : Type} [Field K]

variable [Fintype ι] {B : Type} [CommRing B] [Algebra K[X] B]
    {w : ι → ℕ} {b : Basis ι K[X] B}

local notation "τ" => Algebra.traceForm K[X] B

namespace Weighted

variable [Algebra K B] [IsScalarTower K K[X] B]
    {d : K[X]} (hd : d.Monic) (D : Denominator K[X] B d) (h : Weighted w b)

omit [Fintype ι] [Algebra K B] [IsScalarTower K K[X] B] in
theorem representatives (hd : d.Monic) (D : Denominator K[X] B d)
    (w : ι → ℕ) (b : Basis ι K[X] B) (n : ℕ) (hn : d.natDegree ≤ n)
    (u : Dual K[X] B) : ∃ x : B, FitsDual w b n (u - τ x) := by
  let f := b.constr K[X] (fun i => u (b i) /ₘ d)
  obtain ⟨x, hx⟩ := D.lift f
  refine ⟨x, ?_⟩
  intro i
  rw [hx, LinearMap.sub_apply, LinearMap.smul_apply, show f (b i) = u (b i) /ₘ d from
    b.constr_basis _ _ _, smul_eq_mul, ← eq_sub_iff_add_eq.mpr (modByMonic_add_div _ _)]
  intro hp
  have hh := degree_modByMonic_lt (u (b i)) hd
  rw [degree_eq_natDegree hp, degree_eq_natDegree hd.ne_zero, Nat.cast_lt] at hh
  omega

include h D hd in
theorem trace_dimension :
    finrank K (TraceDefect K[X] B) = 2 * ∑ i, w i := by
  classical
  let n := d.natDegree + Finset.univ.sup w
  have hw (i : ι) : w i ≤ n :=
    (Finset.le_sup (f := w) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  let P := interval (b.equivFun.restrictScalars K) (fun _ => n) w
  let Q := interval (b.dualBasis.equivFun.restrictScalars K) (fun j => n + w j) (fun _ => 0)
  have hq (u : Dual K[X] B) : u ∈ Q ↔ FitsDual w b n u := by
    change (∀ i, Bound (n + w i) 0 (b.dualBasis.repr u i)) ↔ _
    simp only [Basis.dualBasis_repr]
    rfl
  let f := (τ).restrictScalars K
  have hf (x : B) : f x ∈ Q ↔ x ∈ P := by
    rw [hq]
    exact ⟨h.reflect x, h.trace_fits⟩
  have hs (y : Dual K[X] B) : ∃ x, y - f x ∈ Q := by
    obtain ⟨x, hx⟩ := representatives hd D w b n (Nat.le_add_right _ _) y
    exact ⟨x, (hq _).mpr hx⟩
  have H := interval_quotient f P Q D.injective hf hs
  change finrank K (TraceDefect K[X] B) + finrank K P = finrank K Q at H
  refine Nat.add_right_cancel ((show _ + finrank K P = _ from H).trans ?_)
  unfold P Q
  rw [interval_dim, interval_dim, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hw i
  omega

end Weighted

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
