import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutClipped

/-! Continuous sampling from the values of a finite-rank coefficient family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery

open Set Module

theorem samples {A I : Type} [TopologicalSpace A] [Fintype I]
    (f : A → I → ℝ) (h : Continuous f) :
    ∃ (J : Type) (_ : Fintype J) (t : J → A) (r : J → A → ℝ),
      (∀ j, Continuous (r j)) ∧ ∀ b : I → ℝ, ∀ a : A,
        ∑ i, f a i * b i = ∑ j, r j a * (∑ i, f (t j) i * b i) := by
  classical
  obtain ⟨J, t, _, hs, hi⟩ := exists_linearIndependent' ℝ f
  let _ : Finite J := hi.finite
  let _ := Fintype.ofFinite J
  let M := Submodule.span ℝ (range (f ∘ t))
  have hmem (a : A) : f a ∈ M := by
    rw [show M = _ from hs]
    exact Submodule.subset_span (mem_range_self a)
  let v : A → M := fun a => ⟨f a, hmem a⟩
  let b := Basis.span hi
  refine ⟨J, inferInstance, t, fun j a => b.coord j (v a), ?_, ?_⟩
  · intro j
    exact (b.coord j).continuous_of_finiteDimensional.comp (h.subtype_mk hmem)
  intro z a
  have he (i : I) : f a i = ∑ j, b.coord j (v a) * f (t j) i := by
    have hv := congrArg (fun x : M => x.val i) (b.sum_repr (v a))
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Basis.coord_apply, b, v, Basis.span_apply,
      Function.comp_apply] using hv.symm
  simp_rw [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
