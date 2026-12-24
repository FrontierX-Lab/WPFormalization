import Papers.WP.Proof.Local.CoreMarking.CoreInvariance

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.CoreMarking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.FullWordCut WP.V5.Local.FN

lemma coreFrontier_smul (Gamma : SurfaceGroup) (g : Deck Gamma) :
    (fun z : ℍ => (g : PSL2) • z) '' _root_.frontier (coreDomain Gamma.val.group) =
      _root_.frontier (coreDomain Gamma.val.group) := by
  rw [show (fun z : ℍ => (g : PSL2) • z) = (Homeomorph.smul (g : PSL2) : ℍ → ℍ) from rfl,
    (Homeomorph.smul (g : PSL2)).image_frontier]
  change _root_.frontier ((fun z : ℍ => (g : PSL2) • z) '' coreDomain Gamma.val.group) = _
  rw [coreDomain_smul Gamma g]

lemma coreFrontier_invariant (Gamma : SurfaceGroup) (g : Deck Gamma) {z : ℍ}
    (hz : z ∈ _root_.frontier (coreDomain Gamma.val.group)) :
    (g : PSL2) • z ∈ _root_.frontier (coreDomain Gamma.val.group) := by
  rw [← coreFrontier_smul Gamma g]
  exact ⟨z,hz,rfl⟩

lemma frontier_of_conjugateOrInverse (Gamma : SurfaceGroup) (p q : Deck Gamma)
    (he : pslConjugateOrInverse p q)
    (hq : axisSet (q : PSL2) ⊆ _root_.frontier (coreDomain Gamma.val.group)) :
    axisSet (p : PSL2) ⊆ _root_.frontier (coreDomain Gamma.val.group) := by
  obtain ⟨g,hg⟩ := he
  have hAxes : axisSet (q : PSL2) = (fun z : ℍ => (g : PSL2) • z) '' axisSet (p : PSL2) := by
    rcases hg with rfl | rfl
    · exact axisSet_conjugate _ _
    · change axisSet ((g : PSL2)*(p : PSL2)⁻¹*(g : PSL2)⁻¹) = _
      rw [axisSet_conjugate,axisSet_inv]
  intro z hz
  have hgz := hq (hAxes.symm ▸ (show (g : PSL2) • z ∈ (fun z : ℍ => (g : PSL2) • z) '' axisSet (p : PSL2) from ⟨z,hz,rfl⟩))
  simpa only [Subgroup.coe_inv,inv_smul_smul] using coreFrontier_invariant Gamma g⁻¹ hgz

lemma physicalLength_inv (g : PSL2) : physicalLength g⁻¹ = physicalLength g := by
  have he (z : ℍ) : dist z (g⁻¹ • z) = dist z (g • z) := by
    calc
      _ = dist (g • z) (g • (g⁻¹ • z)) := ((isometry_smul ℍ g).dist_eq _ _).symm
      _ = _ := by rw [smul_inv_smul,dist_comm]
  simp only [physicalLength,he]

lemma physicalLength_conjugate (g b : PSL2) : physicalLength (b*g*b⁻¹) = physicalLength g := by
  have hd (z : ℍ) : dist (b • z) ((b*g*b⁻¹) • (b • z)) = dist z (g • z) := by
    simp only [mul_smul,inv_smul_smul,(isometry_smul ℍ b).dist_eq]
  have hr : range (fun z : ℍ => dist z ((b*g*b⁻¹) • z)) = range (fun z : ℍ => dist z (g • z)) := by
    ext r
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨b⁻¹ • z,by simpa only [smul_inv_smul] using (hd (b⁻¹ • z)).symm⟩
    · rintro ⟨z,rfl⟩
      exact ⟨b • z,hd z⟩
  exact congrArg sInf hr

lemma physicalLength_of_conjugateOrInverse (Gamma : SurfaceGroup) (p q : Deck Gamma)
    (he : pslConjugateOrInverse p q) : physicalLength (q : PSL2) = physicalLength (p : PSL2) := by
  obtain ⟨g,hg | hg⟩ := he
  · rw [hg]
    exact physicalLength_conjugate _ _
  · rw [hg]
    change physicalLength ((g : PSL2)*(p : PSL2)⁻¹*(g : PSL2)⁻¹) = _
    rw [physicalLength_conjugate,physicalLength_inv]

end WP.V5.Local.CoreMarking
