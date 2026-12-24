import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLocalizedMap
/-! The actual normalization lattice after passing to a local base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Module TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A)
    [IsLocalization M S]

variable {D B : Type} [CommRing D] [CommRing B]
    [Algebra A D] [Algebra D B] [Algebra A B] [Algebra S B]
    [IsScalarTower A D B] [IsScalarTower A S B]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) B]

variable {E : Type} [CommRing E] [Algebra A E] [Algebra D E] [IsScalarTower A D E]
    [Algebra E (FractionRing D)] [IsIntegralClosure E D (FractionRing D)]
    [IsScalarTower D E (FractionRing D)]
    [Module.Finite A D] [Module.IsTorsionFree A D] [IsReduced D]
    [IsDomain A] [IsPrincipalIdealRing A] [CharZero A] (ha : Injective (algebraMap A S))

attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "T" => S ⊗[A] E

include M ha in
theorem normalize_chart :
    Module.Finite A E ∧ Injective (algebraMap D E) ∧ Module.Finite S B ∧ Free S B ∧
    Module.Finite S (T) ∧ Free S (T) ∧
    ∃ j : B →ₐ[S] (T), Injective j ∧
      (∀ d, j (algebraMap D B d) = algebraMap E (T) (algebraMap D E d)) ∧
      ∃ d : S, d ≠ 0 ∧ ∀ c, d • c ∈ j.toLinearMap.range := by
  obtain ⟨hf,hg,hi,d,hd,hc⟩ :=
    IntegralCover.normalized_line_lattice (R := A) (B := D) (C := E)
  have hB := lattice_free (D := D) (B := B) (S := S) M
  have hC := lattice_free (D := E) (B := T) (S := S) M
  let i := IsScalarTower.toAlgHom A D E
  obtain ⟨j,hj,he⟩ := lattice_map (B := B) (C := T) (S := S) M i hi
  exact ⟨hf,hi,hB.1,hB.2,hC.1,hC.2,j,hj,he,algebraMap A S d,
    fun e => hd (ha (e.trans (map_zero _).symm)), lattice_clear M i j he d hc⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
