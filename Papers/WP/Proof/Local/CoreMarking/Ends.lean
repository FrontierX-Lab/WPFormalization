import Papers.WP.Proof.Local.CoreMarking.Power
import Papers.WP.Proof.Local.CoreMarking.Geometry

noncomputable section
set_option autoImplicit false
set_option linter.dupNamespace false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreMarking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.CuspLabels

lemma axial_of_conjugateOrInverse {Gamma : SurfaceGroup} (p q : Deck Gamma)
    (he : pslConjugateOrInverse p q) (hq : IsAxial (q : PSL2)) : IsAxial (p : PSL2) := by
  obtain ⟨c,hc | hc⟩ := he
  · have h := isAxial_conjugate hq (c : PSL2)⁻¹
    have heq : (c : PSL2)⁻¹*(q : PSL2)*((c : PSL2)⁻¹)⁻¹=(p : PSL2) := by
      rw [hc]
      push_cast
      group
    rwa [heq] at h
  · have h := isAxial_conjugate hq (c : PSL2)⁻¹
    have heq : (c : PSL2)⁻¹*(q : PSL2)*((c : PSL2)⁻¹)⁻¹=(p : PSL2)⁻¹ := by
      rw [hc]
      push_cast
      group
    rw [heq] at h
    simpa only [inv_inv] using isAxial_inv h

namespace CoreMarking
variable {R : CofiniteSurfaceGroup} {Gamma : SurfaceGroup} {a k : ℕ}
  {P : PeripheralSystem R.val (a+k)} {Q : PeripheralSystem Gamma a} {B : BoundarySystem Gamma k}
  (M : CoreMarking R Gamma P Q B)

lemma cusp_classification (b : Deck R.val) :
    IsParabolicPSL (M.representation.hom b) ↔
      ∃ i : Fin a, PowerClass (P.generator (Fin.castAdd k i)) b := by
  change IsParabolicPSL (M.equivalence b : PSL2) ↔ _
  constructor
  · intro hb
    obtain ⟨i,c,m,hm,he⟩ := (Q.complete (M.equivalence b)).mp hb
    have hp : PowerClass (Q.generator i) (M.equivalence b) := ⟨c,m,hm,he⟩
    exact ⟨i,(powerClass_equiv M.equivalence _ b).mp
      ((powerClass_of_conjugateOrInverse _ _ _ (M.cusp_labels i)).mp hp)⟩
  · rintro ⟨i,hp⟩
    have ht := (powerClass_equiv M.equivalence _ b).mpr hp
    obtain ⟨c,m,hm,he⟩ :=
      (powerClass_of_conjugateOrInverse _ _ _ (M.cusp_labels i)).mpr ht
    exact (Q.complete (M.equivalence b)).mpr ⟨i,c,m,hm,he⟩

lemma boundary_axial (i : Fin k) :
    IsAxial (M.representation.hom (P.generator (Fin.natAdd a i))) :=
  axial_of_conjugateOrInverse _ _ (M.boundary_labels i) (axis_isAxial (B.axis i))

lemma boundary_length (i : Fin k) :
    physicalLength (M.representation.hom (P.generator (Fin.natAdd a i))) = B.lengths i := by
  rw [representation_apply,←physicalLength_of_conjugateOrInverse _ _ _ (M.boundary_labels i)]
  exact (psl_period_eq_translationLength _ (B.axis i).axis (B.axis i).isometry
    _ (B.axis i).period_pos (B.axis i).translates).symm

lemma boundary_frontier (i : Fin k) :
    axisSet (M.representation.hom (P.generator (Fin.natAdd a i))) ⊆
      _root_.frontier (CoreCover.coreDomain Gamma.val.group) :=
  frontier_of_conjugateOrInverse _ _ _ (M.boundary_labels i) (B.axisSet_frontier i)

end CoreMarking
end WP.V5.Local.CoreMarking
