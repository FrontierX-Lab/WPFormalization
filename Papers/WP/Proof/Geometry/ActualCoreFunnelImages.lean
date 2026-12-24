import Papers.WP.Proof.Geometry.ActualCoreClosedFunnel

/-! The actual full funnel closures descend to closed original quotient
ends. Original deck translates identify an entire funnel or miss it. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable (G : Subgroup SL(2, ℝ)) (C : Set ℍ) (hInv : Invariant G C)
variable (hconv : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)

include hconv in
/-- The full closed outside halfplane follows the literal original deck
translate of its physical wall. -/
theorem wallTranslate_closure_wallOutside (i : BoundaryWall C) (g : G) :
    (fun x : ℍ => (g : SL(2, ℝ)) • x) '' closure (wallOutside C o ho i) =
      closure (wallOutside C o ho (wallTranslate G C hInv g i)) := by
  let M : ℍ ≃ₜ ℍ := Homeomorph.smul (g : SL(2, ℝ))
  change M '' closure (wallOutside C o ho i) = _
  rw [M.image_closure]
  congr 1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (wallOutside_covariant G C hInv hconv o ho g i x).mpr hx
  · intro hz
    refine ⟨M.symm z,(wallOutside_covariant G C hInv hconv o ho g i (M.symm z)).mp ?_,
      M.apply_symm_apply z⟩
    change M (M.symm z) ∈ _
    rwa [M.apply_symm_apply]

variable (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)

include hInv hconv hc hgeo in
/-- If two closed projected physical funnels meet, then their actual
upper-half-plane walls differ by one original deck translate. -/
theorem wallTranslate_of_projected_closed_wallOutside_meet (i j : BoundaryWall C)
    (hMeet : ((OrbitSurface.projection G '' closure (wallOutside C o ho i)) ∩
      (OrbitSurface.projection G '' closure (wallOutside C o ho j))).Nonempty) :
    ∃ g : G, wallTranslate G C hInv g i = j := by
  obtain ⟨_,⟨x,hx,hxp⟩,⟨y,hy,hyp⟩⟩ := hMeet
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G x y).mp (hxp.trans hyp.symm)
  refine ⟨g,?_⟩
  by_contra hn
  have hy' : y ∈ closure (wallOutside C o ho (wallTranslate G C hInv g i)) :=
    (wallTranslate_closure_wallOutside G C hInv hconv o ho i g) ▸ ⟨x,hx,hg⟩
  exact Set.disjoint_left.mp (closure_wallOutside_pairwise_disjoint C o ho hc hconv hgeo hn) hy' hy

include hInv hconv hc hgeo in
/-- The original quotient identifies entire closed funnel ends when
their projected sets meet. -/
theorem projected_closed_wallOutside_eq_of_meet (i j : BoundaryWall C)
    (hMeet : ((OrbitSurface.projection G '' closure (wallOutside C o ho i)) ∩
      (OrbitSurface.projection G '' closure (wallOutside C o ho j))).Nonempty) :
    OrbitSurface.projection G '' closure (wallOutside C o ho i) =
      OrbitSurface.projection G '' closure (wallOutside C o ho j) := by
  obtain ⟨g,hg⟩ := wallTranslate_of_projected_closed_wallOutside_meet G C hInv hconv o ho
    hc hgeo i j hMeet
  rw [← hg,← wallTranslate_closure_wallOutside G C hInv hconv o ho i g,Set.image_image]
  apply Set.EqOn.image_eq
  intro z _
  exact (OrbitSurface.projection_smul G g z).symm

include hInv hconv hc hgeo in
/-- One actual closed funnel gives a closed subset of the original
quotient, including its genuine attaching wall. -/
theorem projected_closed_wallOutside_isClosed (i : BoundaryWall C) :
    IsClosed (OrbitSurface.projection G '' closure (wallOutside C o ho i)) := by
  let π := OrbitSurface.projection G
  let U := π '' closure (wallOutside C o ho i)
  let X₀ : Set ℍ := (interior C)ᶜ
  rw [← (OrbitSurface.isOpenQuotientMap_projection G).isQuotientMap.isClosed_preimage]
  change IsClosed (π ⁻¹' U)
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  have hPure : π ⁻¹' U ⊆ (interior C)ᶜ := by
    rintro x ⟨z,hz,hπ⟩ hxInt
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G x z).mp hπ.symm
    have hzInt := hg ▸ invariant_interior_smul G C hInv g x hxInt
    have hSub : closure (wallOutside C o ho i) ⊆ (interior C)ᶜ :=
      closure_minimal
        (fun _ hx hInt => Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i)
          hx (interior_subset hInt)) isOpen_interior.isClosed_compl
    exact hSub hz hzInt
  intro x hx
  by_cases hxI : x ∈ interior C
  · apply Filter.mem_of_superset (isOpen_interior.mem_nhds hxI)
    exact fun _ hy hz => hPure hz hy
  have hxWall : ∃ j : BoundaryWall C, x ∈ closure (wallOutside C o ho j) := by
    by_cases hxC : x ∈ C
    · have hxF : x ∈ frontier C := hc.frontier_eq.symm ▸ ⟨hxC,hxI⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp ((boundaryWall_union C hgeo).symm ▸ hxF)
      exact ⟨j,(closure_wallOutside C o ho j).symm ▸ Or.inr hj⟩
    · obtain ⟨j,hj⟩ := outside_covered_by_walls C hc hgeo o ho x hxC
      exact ⟨j,subset_closure hj⟩
  obtain ⟨j,hj⟩ := hxWall
  obtain ⟨V,hV,hVe⟩ := isOpen_induced_iff.mp (closed_wallOutside_open_relative C o ho hc hconv hgeo j)
  have hxV : x ∈ V := by
    change (⟨x,hxI⟩ : X₀) ∈ Subtype.val ⁻¹' V
    rw [hVe]
    exact hj
  apply Filter.mem_of_superset (hV.mem_nhds hxV)
  intro y hy hY
  have hyC : y ∈ (interior C)ᶜ := hPure hY
  have hyj : y ∈ closure (wallOutside C o ho j) := by
    change (⟨y,hyC⟩ : X₀) ∈ Subtype.val ⁻¹' closure (wallOutside C o ho j)
    rw [←hVe]
    exact hy
  have hSame := projected_closed_wallOutside_eq_of_meet G C hInv hconv o ho hc hgeo i j
    ⟨π y,hY,mem_image_of_mem _ hyj⟩
  apply hx
  change π x ∈ OrbitSurface.projection G '' closure (wallOutside C o ho i)
  rw [hSame]
  exact mem_image_of_mem π hj

end WP.Geometry.HyperbolicModel.ConvexDomain
