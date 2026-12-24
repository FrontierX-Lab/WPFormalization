import Papers.WP.Proof.Local.ClusterHulls.LineFamilies

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.ClusterHulls
open WP.External.ShortSupportingPieceGeometry

theorem convex_image (e : ℍ ≃ᵢ ℍ) {K : Set ℍ} (hK : geodesicallyConvex K) :
    geodesicallyConvex (e '' K) := by
  intro a ha s t hs ht r hr
  have hs' : e.symm (a s) ∈ K := by
    obtain ⟨x, hx, he⟩ := hs
    simpa [← he] using hx
  have ht' : e.symm (a t) ∈ K := by
    obtain ⟨x, hx, he⟩ := ht
    simpa [← he] using hx
  exact ⟨e.symm (a r), hK (fun q => e.symm (a q)) (e.symm.isometry.comp ha)
    s t hs' ht' r hr, e.apply_symm_apply _⟩

theorem hull_image_subset (e : ℍ ≃ᵢ ℍ) (W : Set ℍ) :
    closedGeodesicHull (e '' W) ⊆ e '' closedGeodesicHull W := by
  intro x hx
  refine ⟨e.symm x, ?_, e.apply_symm_apply _⟩
  rw [closedGeodesicHull, mem_sInter]
  intro K hK
  have heK : e '' K ∈ {U | IsClosed U ∧ geodesicallyConvex U ∧ e '' W ⊆ U} :=
    ⟨e.toHomeomorph.isClosed_image.mpr hK.1, convex_image e hK.2.1, image_mono hK.2.2⟩
  have hx' : x ∈ e '' K := (mem_sInter.mp hx) _ heK
  obtain ⟨y, hy, he⟩ := hx'
  simpa [← he] using hy

theorem hull_image (e : ℍ ≃ᵢ ℍ) (W : Set ℍ) :
    closedGeodesicHull (e '' W) = e '' closedGeodesicHull W := by
  apply Subset.antisymm (hull_image_subset e W)
  rintro x ⟨y, hy, rfl⟩
  have hw : e.symm '' (e '' W) = W := by
    rw [image_image]
    simp
  have hh := hull_image_subset e.symm (e '' W)
  rw [hw] at hh
  obtain ⟨z, hz, he⟩ := hh hy
  simpa [← he] using hz

theorem hull_interior_image (e : ℍ ≃ᵢ ℍ) (W : Set ℍ) :
    interior (closedGeodesicHull (e '' W)) = e '' interior (closedGeodesicHull W) := by
  rw [hull_image]
  exact (e.toHomeomorph.image_interior _).symm

end WP.V5.Local.ClusterHulls
