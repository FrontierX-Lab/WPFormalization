import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTracePrimitive
/-! Trace lattices over valuation charts are saturated for vertical denominators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {V R S : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing R] [IsDomain R] [CommRing S] [Algebra V R] [Algebra R S]
    (hf : ∀ r : R, ∃ (d : V) (u : R), algebraMap R S u ≠ 0 ∧ algebraMap V R d * u = r)

variable {B : Type} [CommRing B] [Algebra R B] [Module.Finite R B] [Free R B]
    (hs : Surjective (algebraMap R S))
    (hi : Injective (Algebra.traceForm S (S ⊗[R] B)))
    (hu : ∀ d : V, algebraMap R S (algebraMap V R d) ≠ 0 → IsUnit d)
    (hv : Injective (algebraMap V R))

omit [IsDomain R] in
include hs hi in
theorem reduction_zero (b : B) (h : ∀ c, algebraMap R S (Algebra.trace R B (b * c)) = 0) :
    (1 : S) ⊗ₜ[R] b = 0 := by
  apply hi
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := Algebra.TensorProduct.includeRight_surjective B hs x
  rw [Algebra.traceForm_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.trace_apply,
    ← Algebra.baseChange_lmul, LinearMap.trace_baseChange, map_zero]
  exact h c

include hf hs hi hu hv in
theorem saturated (f : Dual R B) (a : V) (ha : a ≠ 0) (x : B)
    (hx : Algebra.traceForm R B x = algebraMap V R a • f) :
    ∃ y, Algebra.traceForm R B y = f := by
  have nz (d : V) (hd : d ≠ 0) : algebraMap V R d ≠ 0 := by simpa using hv.ne hd
  by_cases hh : x = 0
  · refine ⟨0,?_⟩
    apply smul_right_injective (Dual R B) (nz a ha)
    change _ • _ = _ • _
    rw [← hx, hh, map_zero, smul_zero]
  obtain ⟨d,u,hd,hzero,rfl⟩ := primitive_element hf x hh
  rw [map_smul] at hx
  have dv : a ∣ d := by
    rcases ValuationRing.dvd_total a d with h | ⟨c,hc⟩
    · exact h
    rw [hc, map_mul, mul_smul] at hx
    have he := smul_right_injective (Dual R B) (nz d hd) hx
    have hn : algebraMap R S (algebraMap V R c) ≠ 0 := by
      intro h
      apply hzero
      apply reduction_zero hs hi
      intro b
      change algebraMap R S (Algebra.traceForm R B u b) = 0
      rw [he, LinearMap.smul_apply, smul_eq_mul, map_mul, h, zero_mul]
    rw [hc]
    simpa using mul_dvd_mul (dvd_refl d) (show c ∣ 1 from (hu c hn).dvd)
  obtain ⟨c,hc⟩ := dv
  rw [hc,map_mul,mul_smul] at hx
  exact ⟨algebraMap V R c • u, by
    rw [map_smul]
    exact smul_right_injective (Dual R B) (nz a ha) hx⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
