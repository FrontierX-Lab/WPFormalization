import Papers.WP.Proof.Topology.PlanarNormalizedAnnulus
import Papers.WP.Proof.Topology.PlanarDiskBoundaryParameters

noncomputable section
open Set Schoenflies
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.PlanarDiskRegion WP.Topology.PlanarCrosscutClosedCells
open WP.Topology.PlanarDiskBoundaryParameters

namespace WP.Topology.PlanarNestedAnnulus

local notation "e" => WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph

/-- The exact original nested-disk field, with its original inner
parametrization, a derived outer reparametrization, and the exact closed annulus
as range. No extra geometric hypothesis or classical interface is assumed. -/
theorem nested_annulus {f g : ClosedLoop ℂ} (D : DiskBoundedBy f) (E : DiskBoundedBy g)
    (hnest : Set.range D.map ⊆ interior (Set.range E.map)) :
    ∃ A : AnnulusBetween f g,
      Set.range A.map = Set.range E.map \ interior (Set.range D.map) := by
  obtain ⟨F,l,r,hbd,hsq,hop,hC,hcontained,hl,hr,hcross⟩ :=
    PlanarNestedSquareCrosscut.exists_nested_square_crosscut D E hnest
  let C := F '' boundary E
  obtain ⟨H,β,hH0,hH1⟩ := PlanarNormalizedAnnulus.exists_square_cylinder hC hcontained
  let α : LoopCircle ≃ₜ modelCurve := normalizedCoordinates D F hbd
  let γ : LoopCircle ≃ₜ C := normalizedCoordinates E F rfl
  let G : ℂ ≃ₜ Plane := (e).trans F
  have hGE : G '' Set.range E.map = closedRegion C := by
    change (F ∘ e) '' Set.range E.map = _
    rw [Set.image_comp]
    change F '' diskImage E = _
    rw [diskImage_eq_boundary_union_inside,Set.image_union,PlanarSquareNormalization.image_inside]
  have hGD : G '' interior (Set.range D.map) = Plane.openSquare 0 1 := by
    change (F ∘ e) '' interior (Set.range D.map) = _
    rw [Set.image_comp,(e).image_interior]
    exact hop
  have hGT : G '' (Set.range E.map \ interior (Set.range D.map)) =
      closedRegion C \ Plane.openSquare 0 1 := by
    ext y
    constructor
    · rintro ⟨x,⟨hxE,hxD⟩,rfl⟩
      refine ⟨hGE ▸ mem_image_of_mem G hxE,?_⟩
      intro hx
      have hx' : G x ∈ G '' interior (Set.range D.map) := by simpa only [hGD] using hx
      obtain ⟨z,hz,he⟩ := hx'
      exact hxD (G.injective he ▸ hz)
    · rintro ⟨hyE,hyD⟩
      have hyE' : y ∈ G '' Set.range E.map := by simpa only [hGE] using hyE
      obtain ⟨x,hx,rfl⟩ := hyE'
      refine ⟨x,⟨hx,?_⟩,rfl⟩
      intro hxin
      exact hyD (hGD ▸ mem_image_of_mem G hxin)
  let m : C(LoopCircle × unitInterval,ℂ) :=
    ⟨fun p => G.symm (H (α p.1,p.2)).val,by fun_prop⟩
  have hminj : Function.Injective m := by
    intro x y he
    have he' : H (α x.1,x.2) = H (α y.1,y.2) := Subtype.ext (G.symm.injective he)
    have he'' := H.injective he'
    exact Prod.ext (α.injective (congrArg Prod.fst he'')) (congrArg (fun p : modelCurve × unitInterval => p.2) he'')
  let ρ : LoopCircle ≃ₜ LoopCircle := (α.trans β).trans γ.symm
  have hm0 (z : LoopCircle) : m (z,0) = f.circleMap z := by
    change G.symm (H (α z,0)).val = _
    rw [hH0]
    have hz : (α z).val = G (f.circleMap z) := normalizedCoordinates_coe D F hbd z
    rw [hz,G.symm_apply_apply]
  have hm1 (z : LoopCircle) : m (z,1) = g.circleMap (ρ z) := by
    change G.symm (H (α z,1)).val = _
    rw [hH1]
    have hγ : γ (ρ z) = β (α z) := by
      change γ (γ.symm (β (α z))) = _
      exact γ.apply_symm_apply _
    have hz : (β (α z)).val = G (g.circleMap (ρ z)) := by
      rw [← hγ]
      exact normalizedCoordinates_coe E F rfl (ρ z)
    rw [hz,G.symm_apply_apply]
  refine ⟨⟨m,hminj,ρ,hm0,hm1⟩,?_⟩
  change Set.range m = _
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    have hm : (H (α p.1,p.2)).val ∈ G '' (Set.range E.map \ interior (Set.range D.map)) := by
      simpa only [hGT] using (H (α p.1,p.2)).property
    obtain ⟨x,hx,he⟩ := hm
    have hm' : m p = x := by
      change G.symm (H (α p.1,p.2)).val = x
      rw [← he,G.symm_apply_apply]
    exact hm'.symm ▸ hx
  · intro hy
    have hy' : G y ∈ closedRegion C \ Plane.openSquare 0 1 := hGT ▸ mem_image_of_mem G hy
    obtain ⟨p,hp⟩ := H.surjective ⟨G y,hy'⟩
    refine ⟨(α.symm p.1,p.2),?_⟩
    change G.symm (H (α (α.symm p.1),p.2)).val = y
    rw [α.apply_symm_apply]
    change G.symm (H p).val = y
    rw [hp]
    exact G.symm_apply_apply y

end WP.Topology.PlanarNestedAnnulus
