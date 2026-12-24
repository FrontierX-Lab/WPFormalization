import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedStablePencilPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilParameterPullback

/-! A bound on the parameter survives the graded isomorphism and base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)


open Table MvPolynomial
attribute [local instance] standardGrading
local notation "P" => MvPolynomial Bool ℂ

theorem exists_boundedStableParameterPoint (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (_ : Algebra.FiniteType ℂ (Coord (weight m r) none))
      (p : Coord (weight m r) none →ₐ[ℂ] ℂ)
      (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (G : ℕ → Submodule ℂ A)
      (_ : GradedAlgebra G) (s t : A) (e : Fibre p ≃+* A),
      m ≤ 1 + (2 * g + 2) * (2 * g + n) ∧
      (∀ x : ℂ, e (algebraMap P (Fibre p) (C x)) = algebraMap ℂ A x) ∧
      (∀ i : Bool, e (algebraMap P (Fibre p) (X i)) = if i then t else s) ∧
      (∀ j x, e x ∈ G j ↔ Piece p j x) ∧ s ∈ G 1 ∧ t ∈ G 1 ∧
      Proj.basicOpen G s ⊔ Proj.basicOpen G t = ⊤ ∧
      ∃ a : F.prestable.curve ≅ Proj G,
        a.hom ≫ gradedProjToCoefficients G = F.prestable.projection := by
  obtain ⟨A, _, _, G, _, s, t, hs, ht, hc, ⟨m,r,hR,⟨B⟩⟩, a, ha⟩ :=
    exists_boundedStablePencilPresentation F hr
  exact ⟨m, r, Table.finiteType _ _, B.point, A, inferInstance, inferInstance, G,
    inferInstance, s, t, B.fibreEquiv, hR, B.fibreEquiv_C, B.fibreEquiv_X, B.fibreEquiv_homogeneous,
    hs, ht, hc, a, ha⟩

theorem exists_boundedParameterProj (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (p : Coord (weight m r) none →ₐ[ℂ] ℂ)
      (a : F.prestable.curve ≅ curve p), m ≤ 1 + (2 * g + 2) * (2 * g + n) ∧
      a.hom ≫ ground p = F.prestable.projection := by
  obtain ⟨m,r,_,p,A,_,_,G,_,s,t,e,hR,he,_,hh,_,_,_,a,ha⟩ := exists_boundedStableParameterPoint F hr
  let f : Fibre p ≃ₐ[ℂ] A := AlgEquiv.ofRingEquiv (f := e) he
  have hf : ∀ j x, f x ∈ G j ↔ x ∈ grade p j :=
    fun j x => (hh j x).trans (piece_iff_mem p)
  let b : Proj (grade p) ≅ Proj G := projectiveIsoOfDegreeAgreement f.toRingEquiv hf
  have hb : b.hom ≫ gradedProjToCoefficients G = ground p := gradedProjAlgebraEquiv_over f hf
  refine ⟨m, r, p, a ≪≫ b.symm, hR, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hb, Iso.inv_hom_id_assoc, ha]

theorem exists_boundedStableFibre {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n)
    (hr : 2 < 2 * g + n) :
    ∃ (m r : ℕ) (t : param m r →ₐ[ℂ] ℂ) (a : F.prestable.curve ⟶ curve (universalParameter m r)),
      m ≤ 1 + (2 * g + 2) * (2 * g + n) ∧
      IsPullback a F.prestable.projection (family m r)
        (Spec.map (CommRingCat.ofHom t.toRingHom)) := by
  obtain ⟨m,r,t,b,hR,hb⟩ := exists_boundedParameterProj F hr
  obtain ⟨a,ha⟩ := actual_fibre m r t
  refine ⟨m,r,t,b.hom ≫ a,hR,ha.of_iso b.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) ?_ (by simp) (by simp)⟩
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← hb, Iso.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
