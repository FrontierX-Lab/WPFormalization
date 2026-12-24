import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugatePoint

/-! The original quotient-distance formula is preserved by the SAME
conjugator. Conditional metric installation does not choose a new metric. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.QuotientConjugacyProof
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral.ConjugateExponentProof
open Set
open scoped UpperHalfPlane MatrixGroups

lemma conjugate_orbit (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) (z : ℍ) :
    MulAction.orbit Lambda.val.group (C • z)=(fun w : ℍ => C • w) '' MulAction.orbit Gamma.val.group z := by
  ext w
  constructor
  · intro hw
    obtain ⟨a,rfl⟩:=MulAction.mem_orbit_iff.mp hw
    let e:=conjugateDeckEquiv Gamma Lambda C hC
    refine ⟨(e.symm a:PSL2) • z,MulAction.mem_orbit_iff.mpr ⟨e.symm a,rfl⟩,?_⟩
    exact (conjugate_deck_action Gamma Lambda C hC (e.symm a) z).trans
      (congrArg (fun g : Lambda.val.group => (g:PSL2) • (C • z)) (e.apply_symm_apply a))
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨a,rfl⟩:=MulAction.mem_orbit_iff.mp hw
    exact MulAction.mem_orbit_iff.mpr ⟨conjugateDeckEquiv Gamma Lambda C hC a,
      (conjugate_deck_action Gamma Lambda C hC a z).symm⟩

lemma conjugate_orbitDistance (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) (z w : ℍ) :
    orbitDistance Lambda (C • z) (C • w)=orbitDistance Gamma z w := by
  unfold orbitDistance
  rw [conjugate_orbit Gamma Lambda C hC]
  exact Metric.infDist_image (isometry_smul ℍ C)

lemma conjugate_quotientDistance (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (x y : OrbitSurface Gamma) :
    quotientDistance Lambda (conjugatePoint Gamma Lambda C hC x) (conjugatePoint Gamma Lambda C hC y)=
      quotientDistance Gamma x y := by
  obtain ⟨z,rfl⟩:=projection_surjective Gamma x
  obtain ⟨w,rfl⟩:=projection_surjective Gamma y
  exact conjugate_orbitDistance Gamma Lambda C hC z w

def conjugatePointIsometry (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (hGamma : QuotientGeometrySpecification Gamma) (hLambda : QuotientGeometrySpecification Lambda) :
    letI:=metricSpaceFromSpecification Gamma hGamma
    letI:=metricSpaceFromSpecification Lambda hLambda
    OrbitSurface Gamma ≃ᵢ OrbitSurface Lambda := by
  letI:=metricSpaceFromSpecification Gamma hGamma
  letI:=metricSpaceFromSpecification Lambda hLambda
  refine ⟨conjugatePointEquiv Gamma Lambda C hC,Isometry.of_dist_eq ?_⟩
  intro x y
  rw [installed_dist_eq Lambda hLambda,installed_dist_eq Gamma hGamma]
  exact conjugate_quotientDistance Gamma Lambda C hC x y

end WP.V5.Spectral.QuotientConjugacyProof
