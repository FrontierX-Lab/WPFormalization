import Papers.WP.Proof.External.Classical.ActualSurfaceOriginsFromUnit

/-! Global functions on a nonempty proper integral scheme form a finite extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private theorem finite_into_chart {A B : Type} [CommRing A] [CommRing B] [Nontrivial B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K B] (ha : IsField A)
    (r : A →ₐ[K] B) : Module.Finite K A := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  let _ : Module.Finite K (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing K _
  let u := (Ideal.Quotient.mkₐ K m).comp r
  let _ := ha.toField
  exact Module.Finite.of_injective u.toLinearMap u.injective

/-- No geometric connectedness or rational point is needed. Evaluate global
functions in a maximal residue field of a nonempty affine chart. -/
theorem properIntegral_ground_finite [IsIntegral X] [IsProper q] :
    letI := GroundSections.groundAlgebra q
    Module.Finite K Γ(X, ⊤) := by
  let _ := GroundSections.groundAlgebra q
  let _ : Algebra.IsIntegral K Γ(X, ⊤) := by
    have h : (GroundSections.constants q).hom.IsIntegral := by
      apply RingHom.isIntegral_respectsIso.2
        (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
      exact isIntegral_appTop_of_universallyClosed q
    exact algebraMap_isIntegral_iff.mp h
  have ha : IsField Γ(X, ⊤) := isField_of_isIntegral_of_isField' (Field.toIsField K)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) by trivial)
  let _ : Nonempty U := ⟨⟨x, hx⟩⟩
  let _ := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra.FiniteType K Γ(X, U) := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.finiteType_respectsIso.2
      (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact q.finiteType_appLE (isAffineOpen_top _) hu _
  have ht : affineGroundConstants q ⊤ = GroundSections.constants q :=
    congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) q.appLE_eq_app
  have hr := affineGroundConstants_restrict q (show U ≤ ⊤ from le_top)
  rw [ht] at hr
  let r : Γ(X, ⊤) →ₐ[K] Γ(X, U) :=
    { __ := (X.presheaf.map (homOfLE le_top).op).hom
      commutes' := fun a => ConcreteCategory.congr_hom hr a }
  exact finite_into_chart ha r

end WP.NefFoundations.NativeCuts
