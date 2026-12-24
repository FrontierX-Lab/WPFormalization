import Papers.WP.Proof.AlgebraicGeometry.ActualStablePencilPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFibre

/-! Complex stable curves occur among the homogeneous parameter algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)


open Table MvPolynomial
local notation "P" => MvPolynomial Bool ℂ

/-- For any stable complex curve one can choose a finite type table space and
a complex point whose homogeneous ring recovers the curve by Proj. This
statement retains the base field, both coordinates and the entire grading. -/
theorem exists_stableParameterPoint (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (_ : Algebra.FiniteType ℂ (Coord (weight m r) none))
      (p : Coord (weight m r) none →ₐ[ℂ] ℂ)
      (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (G : ℕ → Submodule ℂ A)
      (_ : GradedAlgebra G) (s t : A) (e : Fibre p ≃+* A),
      (∀ x : ℂ, e (algebraMap P (Fibre p) (C x)) = algebraMap ℂ A x) ∧
      (∀ i : Bool, e (algebraMap P (Fibre p) (X i)) = if i then t else s) ∧
      (∀ j x, e x ∈ G j ↔ Piece p j x) ∧ s ∈ G 1 ∧ t ∈ G 1 ∧
      Proj.basicOpen G s ⊔ Proj.basicOpen G t = ⊤ ∧
      ∃ a : F.prestable.curve ≅ Proj G,
        a.hom ≫ gradedProjToCoefficients G = F.prestable.projection := by
  obtain ⟨A, _, _, G, _, s, t, hs, ht, hc, ⟨m,r,⟨B⟩⟩, a, ha⟩ :=
    exists_stablePencilPresentation F hr
  exact ⟨m, r, Table.finiteType _ _, B.point, A, inferInstance, inferInstance, G,
    inferInstance, s, t, B.fibreEquiv, B.fibreEquiv_C, B.fibreEquiv_X, B.fibreEquiv_homogeneous,
    hs, ht, hc, a, ha⟩


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
