import Papers.WP.Proof.Local.GenuineCutModuli.ActualCommonComponentLift

/-! Align the two actual lifts before comparing their covering actions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

universe u
variable {S : QuotientSurface.{u}} {M : Set S.Point} {U V : Set ℍ}
    {D E : Subgroup SL(2, ℝ)} {F G : ℍ ≃ₜ ℍ}

theorem ChamberLift.translate (L : ChamberLift S M D F U)
    (hc : S.domain = univ) (d : S.Γ) :
    ChamberLift S M D (F.trans d.val.toHomeomorph) (d.val '' U) := by
  have hu (z : ℍ) : z ∈ S.domain := by rw [hc];trivial
  have he (x : ℍ) : S.project x = S.project (d.val x) :=
    (S.fibers _ (hu _) _ (hu _)).mpr ⟨d,rfl⟩
  refine ⟨d.val.toHomeomorph.isOpenMap _ L.isOpen,L.connected.image _ d.val.continuous.continuousOn,
    ?_,?_,?_⟩
  · rw [image_image,← L.image]
    exact image_congr fun x _ => (he x).symm
  · intro a
    obtain ⟨b,hb,ha⟩ := L.acts a
    refine ⟨d*b*d⁻¹,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      change d.val (b.val (d.val.symm (d.val x))) ∈ _
      rw [IsometryEquiv.symm_apply_apply]
      exact mem_image_of_mem _ (hb hx)
    · intro x
      change d.val (F (a • x)) = d.val (b.val (d.val.symm (d.val (F x))))
      rw [IsometryEquiv.symm_apply_apply,ha]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    obtain ⟨a,ha⟩ := L.fibers x hx y hy ((he x).trans (h.trans (he y).symm))
    refine ⟨a,?_⟩
    change d.val (F (a • F.symm (d.val.symm (d.val x)))) = d.val y
    rw [IsometryEquiv.symm_apply_apply,ha]

theorem common_chamber_realization (hc : S.domain = univ)
    (L : realizesChamber S M D) (R : realizesChamber S M E) :
    ∃ (F G : ℍ ≃ₜ ℍ) (U : Set ℍ), ChamberLift S M D F U ∧ ChamberLift S M E G U := by
  obtain ⟨F,U,hu⟩ := L
  obtain ⟨G,V,hv⟩ := R
  obtain ⟨x,hx⟩ := hu.connected.nonempty
  have hp := mem_image_of_mem S.project hx
  rw [hu.image,← hv.image] at hp
  obtain ⟨y,hy,he⟩ := hp
  have hall (z : ℍ) : z ∈ S.domain := by rw [hc];trivial
  obtain ⟨d,rfl⟩ := (S.fibers _ (hall _) _ (hall _)).mp he
  have ht := hv.translate hc d
  have hdy : d.val y ∈ d.val '' V := mem_image_of_mem _ hy
  have heq : U = d.val '' V :=
    Subset.antisymm (ht.contains hc hu.connected.isPreconnected hu.image.subset ⟨_,hx,hdy⟩)
      (hu.contains hc ht.connected.isPreconnected ht.image.subset ⟨_,hdy,hx⟩)
  exact ⟨F,_,U,hu,heq.symm ▸ ht⟩

end WP.V5.GenuineChildCut
