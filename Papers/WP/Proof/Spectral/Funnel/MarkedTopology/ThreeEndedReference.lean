import Papers.WP.Proof.Spectral.Funnel.MarkedTopology.MarkedQuotientHomeomorphism

/-! The actual (0,3) reference has no internal pants cut. Its genuine
component topology identifies the WHOLE actual reference quotient with the
three-ended sphere, rather than merely assigning a numeric genus. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MarkedTopologyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open Set

lemma reference_pants03_homeomorphic (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) : Nonempty (OrbitSurface R.val ≃ₜ PantsInterior) := by
  have hcut : surfaceCutComplement pants.axis=univ := by
    ext q
    change (∀ i,q∉curveTrace (pants.axis i)) ↔ True
    constructor
    · intro _
      trivial
    · intro _ i
      have hi := i.isLt
      change i.val < 0 at hi
      omega
  let c := pants.componentCount.symm ⟨0,by norm_num⟩
  have hc (q : SurfaceCutPoint pants.axis) : ConnectedComponents.mk q=c := by
    apply pants.componentCount.injective
    apply Fin.ext
    have hq := (pants.componentCount (ConnectedComponents.mk q)).isLt
    have hc := (pants.componentCount c).isLt
    omega
  have hf : {q : SurfaceCutPoint pants.axis | ConnectedComponents.mk q=c}=univ := by
    ext q
    exact iff_of_true (hc q) (mem_univ q)
  let ec : SurfaceComponentPoints pants.axis c ≃ₜ SurfaceCutPoint pants.axis :=
    (Homeomorph.setCongr hf).trans (Homeomorph.Set.univ _)
  let ep : SurfaceCutPoint pants.axis ≃ₜ OrbitSurface R.val :=
    (Homeomorph.setCongr hcut).trans (Homeomorph.Set.univ _)
  obtain ⟨e⟩ := pants.componentTopology c
  exact ⟨ep.symm.trans (ec.symm.trans e)⟩

/-- This uses the actual equivariant plane marking already in the SAME
mixed-admissible source. It does not classify a group from numerical type. -/
lemma mixed_pants03_homeomorphic (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (L : Fin 3→ℝ) (rho : BorderedWP.MarkedRepresentation P L) :
    Nonempty (OrbitSurface (BorderedWP.markedImage rho) ≃ₜ PantsInterior) := by
  obtain ⟨f,_,hf⟩ := rho.property.marking
  obtain ⟨e⟩ := reference_pants03_homeomorphic R P pants
  exact ⟨(markedQuotientHomeomorph R rho.val rho.property.discrete rho.property.torsionFree f hf).symm.trans e⟩

end WP.V5.Spectral.MarkedTopologyProof
