import Papers.WP.Proof.AlgebraicGeometry.ActualValuationFiniteResidueLift

/-! Homogeneous relations over a torsion-free valuation algebra are finitely generated. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open MvPolynomial IsLocalRing

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
variable {σ : Type} [Finite σ]

local notation "P" => MvPolynomial σ V

variable {B : Type} [CommRing B] [Algebra V B]

def homogeneousRelations (f : (P) →ₐ[V] B) : Set (P) :=
  {p | f p = 0 ∧ ∃ n, p.IsHomogeneous n}

attribute [local instance] MvPolynomial.gradedAlgebra

theorem homogeneous_kernel_fg [Module.IsTorsionFree V B] (f : (P) →ₐ[V] B) :
    (Ideal.span (homogeneousRelations f)).FG := by
  let s := homogeneousRelations f
  let I := Ideal.span s
  have hi : I ≤ RingHom.ker f := Ideal.span_le.mpr fun _ hx => hx.1
  obtain ⟨t, ht, hts, hr⟩ := residue_lifting s
  let J := Ideal.span t
  have hji : J ≤ I := Ideal.span_mono hts
  have hj : J.IsHomogeneous (homogeneousSubmodule σ V) := by
    apply Ideal.homogeneous_span
    intro x hx
    obtain ⟨n, hn⟩ := (hts hx).2
    exact ⟨n, hn⟩
  have hij : I ≤ J := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨n, hn⟩ := hx.2
    have hk (y) (hy : y ∈ homogeneousSubmodule σ V n) :
        f.toLinearMap y = 0 ↔ y ∈ I.restrictScalars V := by
      refine ⟨fun h => Ideal.subset_span ?_, fun h => hi h⟩
      exact ⟨h, n, hy⟩
    have hle := filtered_nakayama f.toLinearMap (homogeneousSubmodule_fg σ V n)
      (homogeneousComponent n) (homogeneousComponent_mem n)
      (fun _ h => homogeneousComponent_eq_self h) hk
      (show J.restrictScalars V ≤ I.restrictScalars V from hji)
      (fun _ h => homogeneousComponent_mem_of_mem hj h n) hr
    exact hle ⟨hn, Ideal.subset_span hx⟩
  change I.FG
  rw [le_antisymm hij hji]
  exact Submodule.fg_span ht

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
