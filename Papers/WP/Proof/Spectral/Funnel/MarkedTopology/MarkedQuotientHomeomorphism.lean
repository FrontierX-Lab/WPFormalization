import Papers.WP.Proof.Local.BorderedWP.Representations

/-! A genuine equivariant marking HOMEOMORPHISM descends to the actual
quotients. A bare genus/cusp label or an abstract group isomorphism is not used. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MarkedTopologyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open Set
open scoped UpperHalfPlane

variable (R : CofiniteSurfaceGroup) (rho : Representation R)
    (hd : DiscreteTopology rho.hom.range) (ht : TorsionFree rho.hom.range)
    (f : ℍ ≃ₜ ℍ) (hf : ∀ (a : Deck R.val) (z : ℍ), f ((a:PSL2) • z)=rho.hom a • f z)

def markedQuotientPoint : OrbitSurface R.val→OrbitSurface (representationImage R rho hd ht) :=
  Quotient.map f (by
    intro z w hzw
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp hzw
    exact MulAction.mem_orbit_iff.mpr
      ⟨⟨rho.hom a,⟨a,rfl⟩⟩,(hf a w).symm.trans (congrArg f ha)⟩)

lemma markedQuotientPoint_bijective : Function.Bijective (markedQuotientPoint R rho hd ht f hf) := by
  constructor
  · intro x y hxy
    obtain ⟨z,rfl⟩ := projection_surjective R.val x
    obtain ⟨w,rfl⟩ := projection_surjective R.val y
    obtain ⟨a,ha⟩ := (projection_eq_iff (representationImage R rho hd ht) (f z) (f w)).mp hxy
    obtain ⟨b,hb⟩ := a.property
    apply (projection_eq_iff R.val z w).mpr
    refine ⟨b,f.injective ?_⟩
    change f ((b:PSL2) • z)=f w
    rw [hf,hb]
    exact ha
  · intro x
    obtain ⟨z,rfl⟩ := projection_surjective (representationImage R rho hd ht) x
    refine ⟨projection R.val (f.symm z),?_⟩
    change projection (representationImage R rho hd ht) (f (f.symm z))=_
    rw [f.apply_symm_apply]

def markedQuotientEquiv : OrbitSurface R.val ≃ OrbitSurface (representationImage R rho hd ht) :=
  Equiv.ofBijective (markedQuotientPoint R rho hd ht f hf)
    (markedQuotientPoint_bijective R rho hd ht f hf)

lemma markedQuotientPoint_continuous : Continuous (markedQuotientPoint R rho hd ht f hf) := by
  apply (isOpenQuotientMap_projection R.val).isQuotientMap.continuous_iff.mpr
  change Continuous (fun z : ℍ=>projection (representationImage R rho hd ht) (f z))
  exact (continuous_projection (representationImage R rho hd ht)).comp f.continuous

lemma markedQuotientEquiv_symm_continuous : Continuous (markedQuotientEquiv R rho hd ht f hf).symm := by
  apply (isOpenQuotientMap_projection (representationImage R rho hd ht)).isQuotientMap.continuous_iff.mpr
  have he : (markedQuotientEquiv R rho hd ht f hf).symm ∘ projection (representationImage R rho hd ht)=
      projection R.val ∘ f.symm := by
    funext z
    apply (markedQuotientEquiv R rho hd ht f hf).injective
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
    change projection (representationImage R rho hd ht) z=
      projection (representationImage R rho hd ht) (f (f.symm z))
    rw [f.apply_symm_apply]
  rw [he]
  exact (continuous_projection R.val).comp f.symm.continuous

def markedQuotientHomeomorph : OrbitSurface R.val ≃ₜ OrbitSurface (representationImage R rho hd ht) where
  toEquiv := markedQuotientEquiv R rho hd ht f hf
  continuous_toFun := markedQuotientPoint_continuous R rho hd ht f hf
  continuous_invFun := markedQuotientEquiv_symm_continuous R rho hd ht f hf

end WP.V5.Spectral.MarkedTopologyProof
