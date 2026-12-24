import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspConjugacy
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea

/-! Actual physical cuff recognition on the SAME generated source group.
The frontier conclusion is proved from the genuine original marked peripheral;
it is not a model-result field in an ordinary source specification. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Spectral
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.QuotientConjugacyProof Set
open scoped UpperHalfPlane MatrixGroups

lemma inverse_axisSet (g : PSL2) : axisSet g⁻¹=axisSet g := by
  have hd (z : ℍ) : dist z (g⁻¹ • z)=dist z (g • z) := by
    calc
      dist z (g⁻¹ • z)=dist (g • z) (g • (g⁻¹ • z)) :=
        ((isometry_smul ℍ g).dist_eq _ _).symm
      _=dist z (g • z) := by rw [smul_inv_smul,dist_comm]
  have hf : (fun z : ℍ=>dist z (g⁻¹ • z))=(fun z : ℍ=>dist z (g • z)) := funext hd
  ext z
  change dist z (g⁻¹ • z)=sInf (range (fun x : ℍ=>dist x (g⁻¹ • x))) ↔ _
  rw [hd z,hf]
  rfl

lemma conjugate_axis_frontier (Gamma Lambda : SurfaceGroup) (C g : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (hg : axisSet g ⊆ frontier (CoreCover.coreDomain Gamma.val.group)) :
    axisSet (C*g*C⁻¹) ⊆ frontier (CoreCover.coreDomain Lambda.val.group) := by
  rw [conjugate_axisSet,conjugate_coreDomain Gamma Lambda C hC]
  change (Homeomorph.smul C) '' axisSet g ⊆
    frontier ((Homeomorph.smul C) '' CoreCover.coreDomain Gamma.val.group)
  rw [←(Homeomorph.smul C).image_frontier]
  exact Set.image_mono hg

/-- The literal AB axis is on the literal actual source core frontier, at
physical waist x0. This follows from the original positive labelled cuff,
with its actual conjugacy and inverse branches retained. -/
theorem actual_AB_core_frontier (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i, 0 < x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    axisSet (QuotientGroup.mk (parabolicA (2*Real.cosh (x 0/4))*
      parabolicB (2*Real.cosh (x 0/4))) : PSL2) ⊆
      frontier (CoreCover.coreDomain (sourceParabolicAtWaist (x 0) (hx 0)).val.group) := by
  obtain ⟨C,hC,d,hd,hper⟩:=marked_two_cusp_conjugacy R P pants x hx rho
  have hf := rho.property.boundary_frontier (2:Fin 3) (hx 0)
  have h1 := conjugate_axis_frontier (BorderedWP.markedImage rho)
    (sourceParabolicAtWaist (x 0) (hx 0)) C (rho.val.hom (P.generator 2)) hC hf
  have hinv : (sourceParabolicAtWaist (x 0) (hx 0)).val.group.map
      (MulAut.conj d⁻¹).toMonoidHom=(sourceParabolicAtWaist (x 0) (hx 0)).val.group :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      ((sourceParabolicAtWaist (x 0) (hx 0)).val.group.le_normalizer
        ((sourceParabolicAtWaist (x 0) (hx 0)).val.group.inv_mem hd))
  have h2 := conjugate_axis_frontier (sourceParabolicAtWaist (x 0) (hx 0))
    (sourceParabolicAtWaist (x 0) (hx 0)) d⁻¹
    (C*rho.val.hom (P.generator 2)*C⁻¹) hinv h1
  rcases hper with h|h
  · rw [h] at h2
    have he (a : PSL2) : d⁻¹*(d*a*d⁻¹)*(d⁻¹)⁻¹=a := by group
    rwa [he] at h2
  · rw [h] at h2
    have he (a : PSL2) : d⁻¹*(d*a⁻¹*d⁻¹)*(d⁻¹)⁻¹=a⁻¹ := by group
    rwa [he,inverse_axisSet] at h2

end WP.V5.Spectral.MarkedTwoCuspProof
