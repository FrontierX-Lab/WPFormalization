import Papers.WP.Proof.Geometry.ActualCuspDepthTransition.Radius

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspDepthTransition
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FiniteCuspCap Set
open scoped UpperHalfPlane MatrixGroups

/-- The coordinate norm at EVERY smaller cutoff is determined by the
actual geometric cusp region. Injectivity and cutoff compatibility come
from the existing same-frame original inclusion, not a wanted field. -/
theorem cuspDiskInclusion_mem_depth_iff (Γ:Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (gamma:Γ) (hgamma:gamma≠1)
    (ht:|Matrix.trace (gamma:SL(2,ℝ)).val|=2)
    (hp : ∀ h : Γ, ∀ m : ℕ, 2 ≤ m → h ^ m ≠ gamma)
    (P:SL(2,ℝ)) (q:ℝ)
    (hform:inFrame P gamma=unipotent q ∨ inFrame P gamma= -unipotent q)
    (hq:q≠0) (e:ℝ) (he:0<e) (hes:e≤1/4) (d:ℝ) (hd:0<d) (hde:d<e)
    (w:PuncturedDisk (cuspDiskRadius e)):
    cuspDiskInclusion Γ gamma P q hform hq e he w∈cuspRegion Γ d gamma↔
      ‖w.val‖<cuspDiskRadius d:=by
  rw [←range_cuspDiskInclusion Γ gamma P q hform hq d hd]
  constructor
  · rintro ⟨v,hv⟩
    have hvE:‖v.val‖<cuspDiskRadius e:=
      v.property.2.trans (cuspDiskRadius_strictMono hd hde)
    let vE:PuncturedDisk (cuspDiskRadius e):=⟨v.val,v.property.1,hvE⟩
    have hcompat:cuspDiskInclusion Γ gamma P q hform hq e he vE=
        cuspDiskInclusion Γ gamma P q hform hq d hd v:=
      cuspDiskInclusion_depth_compatible Γ gamma P q hform hq e d he hd
        v.val vE.property v.property
    have hinj:Function.Injective (cuspDiskInclusion Γ gamma P q hform hq e he):=
      (cuspDiskInclusion_isOpenEmbedding Γ gamma hgamma ht hp P q hform hq e he hes).injective
    have heq:vE=w:=hinj (hcompat.trans hv)
    have hval:v.val=w.val:=congrArg Subtype.val heq
    rw [←hval]
    exact v.property.2
  · intro hw
    refine ⟨⟨w.val,w.property.1,hw⟩,?_⟩
    exact (cuspDiskInclusion_depth_compatible Γ gamma P q hform hq e d he hd
      w.val w.property ⟨w.property.1,hw⟩).symm

end WP.V5.Spectral.CuspDepthTransition
