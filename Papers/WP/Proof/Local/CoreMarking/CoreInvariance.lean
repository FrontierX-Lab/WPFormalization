import Papers.WP.Proof.Local.CoreMarking.Marking
import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Local.FullWordCut.AxisSets

/-! The actual all-axis convex core is invariant under its own actual PSL
subgroup, proved from the fixed hull definition rather than assumed. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreMarking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.CuspLabels WP.V5.Local.FullWordCut

lemma coreDomain_smul (Gamma : SurfaceGroup) (g : Deck Gamma) :
    (fun z : ℍ => (g : PSL2) • z) '' coreDomain Gamma.val.group = coreDomain Gamma.val.group := by
  have hsub (b : Deck Gamma) : coreDomain Gamma.val.group ⊆
      (fun z : ℍ => (b : PSL2) • z) ⁻¹' coreDomain Gamma.val.group := by
    apply hull_minimal
    · exact (coreDomain_closed Gamma.val.group).preimage (isometry_smul ℍ (b : PSL2)).continuous
    · intro a ha s t hs ht r hr
      exact coreDomain_convex Gamma.val.group (fun u => (b : PSL2) • a u)
        ((isometry_smul ℍ (b : PSL2)).comp ha) s t hs ht r hr
    · intro z hz
      obtain ⟨a,hz⟩ := mem_iUnion.mp hz
      obtain ⟨ha,hz⟩ := mem_iUnion.mp hz
      apply axisSet_subset_core Gamma.val.group ((b : PSL2)*(a : PSL2)*(b : PSL2)⁻¹)
        (b*a*b⁻¹).property (isAxial_conjugate ha (b : PSL2))
      rw [axisSet_conjugate]
      exact ⟨z,hz,rfl⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact hsub g hz
  · intro z hz
    exact ⟨(g : PSL2)⁻¹ • z,hsub g⁻¹ hz,smul_inv_smul _ _⟩

end WP.V5.Local.CoreMarking
