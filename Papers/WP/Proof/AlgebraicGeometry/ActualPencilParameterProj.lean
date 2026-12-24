import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPieceBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePencilParameterPoint
import Papers.WP.Proof.AlgebraicGeometry.GradedProjAlgebraEquiv

/-! The relative Proj is defined by the parameters alone. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table MvPolynomial

variable {m r : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (p : Coord (weight m r) none →ₐ[ℂ] R)

@[instance_reducible] def standardGrading : GradedAlgebra (grade p) :=
  grading p rfl

attribute [local instance] standardGrading

def curve : Scheme.{0} := Proj (grade p)

def ground : curve p ⟶ Spec (CommRingCat.of R) := gradedProjToCoefficients (grade p)

variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)

/-- No choice of auxiliary graded algebra is needed in the resulting presentation. -/
theorem exists_parameterProj (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (p : Coord (weight m r) none →ₐ[ℂ] ℂ)
      (a : F.prestable.curve ≅ curve p), a.hom ≫ ground p = F.prestable.projection := by
  obtain ⟨m,r,_,p,A,_,_,G,_,s,t,e,he,_,hh,_,_,_,a,ha⟩ := exists_stableParameterPoint F hr
  let f : Fibre p ≃ₐ[ℂ] A := AlgEquiv.ofRingEquiv (f := e) he
  have hf : ∀ j x, f x ∈ G j ↔ x ∈ grade p j :=
    fun j x => (hh j x).trans (piece_iff_mem p)
  let b : Proj (grade p) ≅ Proj G := projectiveIsoOfDegreeAgreement f.toRingEquiv hf
  have hb : b.hom ≫ gradedProjToCoefficients G = ground p := gradedProjAlgebraEquiv_over f hf
  refine ⟨m, r, p, a ≪≫ b.symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hb, Iso.inv_hom_id_assoc, ha]


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
