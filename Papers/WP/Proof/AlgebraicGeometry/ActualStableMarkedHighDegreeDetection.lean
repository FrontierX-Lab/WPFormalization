import Papers.WP.Proof.AlgebraicGeometry.ActualLogarithmicHighDegreeFaithfulness
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicMarkedIsoArbitraryBase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexLogarithmicProj

/-! Faithfulness of the high-degree action on the original
logarithmic section algebra over every complex affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem proj_eq {C D R : Type} [CommRing C] [CommRing D] [CommRing R]
    [Algebra R C] [Algebra R D] {U : ℕ → Submodule R C} {V : ℕ → Submodule R D}
    [GradedAlgebra U] [GradedAlgebra V] (e f : C ≃+* D)
    (he : ∀ n x, e x ∈ V n ↔ x ∈ U n) (hf : ∀ n x, f x ∈ V n ↔ x ∈ U n) (h : e = f) :
    projectiveIsoOfDegreeAgreement e he = projectiveIsoOfDegreeAgreement f hf := by
  subst f
  rfl

variable {R : Type} [CommRing R] [Algebra ℂ R] {g n : ℕ}
    {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    (B : ActualStableLogarithmicFiniteFramesArbitraryBase H)

private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(F.prestable.curve, O A i ⊓ O A j) :=
  actualOpenFrameTransition (O A) A.frame i j

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1400000 in
-- Keep the two original marked maps and their ground-graded actions together.
/-- For any cutoff, agreement on all homogeneous pieces above the
cutoff forces equality of the marked isomorphisms themselves. -/
theorem actualStableMarkedIso_ext_highLogarithmicPowers (hRange : 2 < 2 * g + n)
    (a b : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks) (m : ℕ)
    (h : ∀ d, m ≤ d → ∀ x ∈ actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A d,
      actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a A B x =
        actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase b A B x) :
    a = b := by
  let hF := actualStableComplexLogarithmicProj_affinePositiveCover F A hRange
  let hH := actualStableComplexLogarithmicProj_affinePositiveCover H B hRange
  have hc : actualZariskiLineSectionProj_hasPositiveCover (O A) (u A) := by
    intro x
    obtain ⟨d, hd, s, _, hx⟩ := hF x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨d, hd, s, i, hi⟩
  let f := actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase a A B
  let k := actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase b A B
  have he : f.toRingEquiv = k.toRingEquiv := by
    refine actualZariskiLineSectionRing_iso_ext_high (O A) (u A)
      (fun i j => (actualOpenFrameTransition (O A) A.frame i j).isUnit)
      hc f.toRingEquiv k.toRingEquiv ?_ m h
    intro d x hx
    apply (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade
      b A B d (k.symm (f x))).mp
    change k (k.symm (f x)) ∈ _
    rw [k.apply_symm_apply]
    exact (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade
      a A B d x).mpr hx
  have hp : actualStableLogarithmicGroundProj_markedIso_arbitraryBase a A B =
      actualStableLogarithmicGroundProj_markedIso_arbitraryBase b A B :=
    proj_eq f.toRingEquiv k.toRingEquiv
      (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade a A B)
      (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade b A B) he
  have ha := actualStableLogarithmicGroundProj_markedIso_arbitraryBase_naturality a A B hF hH
  have hb := actualStableLogarithmicGroundProj_markedIso_arbitraryBase_naturality b A B hF hH
  rw [hp] at ha
  have hi : a.iso.inv = b.iso.inv :=
    (cancel_epi (actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F A hF).hom).mp
      (ha.symm.trans hb)
  have hi' : a.iso.symm = b.iso.symm := Iso.ext hi
  exact MarkedFamilyIso.ext_iso (congrArg Iso.symm hi')

end WP.AlgebraicGeometry.MarkedCurves
