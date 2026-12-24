import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeThreeTermCechLift
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! A nilpotent maximal ideal gives actual residue surjectivity detection
without a finiteness hypothesis on the original cokernel. -/
noncomputable section
set_option autoImplicit false

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

/-- A genuine linear map that is surjective modulo a nilpotent maximal
ideal is surjective over the original local ring. -/
theorem actualLinearMap_surjective_of_nilpotent_residueSurjective
    {R X Y : Type} [CommRing R] [IsLocalRing R] [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] (d : X →ₗ[R] Y)
    (hNil : IsNilpotent (IsLocalRing.maximalIdeal R))
    (h : Function.Surjective (d.lTensor (IsLocalRing.ResidueField R))) :
    Function.Surjective d := by
  let Q := Y ⧸ LinearMap.range d
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  have hQ₀ : Subsingleton (k ⊗[R] Q) := by
    have hq := (LinearMap.range d).mkQ_surjective
    have hExact := lTensor_exact k d.exact_map_mkQ_range hq
    refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
    obtain ⟨y,hy⟩ := LinearMap.lTensor_surjective k hq z
    obtain ⟨x,rfl⟩ := h y
    exact hy.symm.trans (hExact.apply_apply_eq_zero x)
  let e := TensorProduct.quotTensorEquivQuotSMul Q m
  have hm : (m • ⊤ : Submodule R Q) = ⊤ := by
    apply top_unique
    intro q _
    apply (Submodule.Quotient.mk_eq_zero (p := (m • ⊤ : Submodule R Q)) (x := q)).mp
    exact e.symm.injective (hQ₀.elim _ _)
  have hp (n : ℕ) : (m ^ n • ⊤ : Submodule R Q) = ⊤ := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', Submodule.mul_smul, ih, hm]
  obtain ⟨n,hn⟩ := hNil
  have hn' : m ^ n = 0 := hn
  have hb := hp n
  rw [hn', zero_smul, Submodule.zero_eq_bot] at hb
  have hQ : Subsingleton Q := by
    constructor
    intro x y
    have z (q : Q) : q = 0 := by
      have hq : q ∈ (⊤ : Submodule R Q) := Submodule.mem_top
      rw [← hb] at hq
      exact (Submodule.mem_bot (R := R) (M := Q)).mp hq
    exact (z x).trans (z y).symm
  apply LinearMap.range_eq_top.mp
  by_contra hTop
  exact (not_nontrivial_iff_subsingleton.mpr hQ)
    (Submodule.Quotient.nontrivial_iff.mpr (by simpa [ne_comm] using hTop))

end WP.AlgebraicGeometry
