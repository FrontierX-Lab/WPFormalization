import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInterior
import Papers.WP.Proof.Geometry.SourceCoincidentPrimitiveTraces
import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes
import Papers.WP.Proof.External.ShortFillingGeometry

/-! Convex carriers with empty interior. The actual representative of any primitive
already fills the whole line in the cover. No area lower bound is used. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.RecordsProof
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.V5.Local.ClusterHulls
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicGaussBonnet

/-- A point off the line gives a nondegenerate Klein triangle inside the domain. -/
theorem weak_empty_axis (B : BorderedGeometry.{u, v})
    (he : ¬ (interior B.surface.domain).Nonempty) (γ : B.curves.Primitive) :
    range (B.curves.representative γ).axis = B.surface.domain := by
  let a := (B.curves.representative γ).axis
  have ha : Isometry a := (B.curves.representative γ).isometry
  have hline (s : ℝ) : a s ∈ B.surface.domain := (B.curves.representative γ).in_domain s
  apply Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact hline s
  intro r hr
  by_contra ht
  apply he
  let p := a 0
  let q := a 1
  have hpq : klein p ≠ klein q :=
    fun h => zero_ne_one (ha.injective (klein_injective h))
  obtain ⟨f, _, hf⟩ := exists_affine_of_isLine (show IsLine (range a) from ⟨a, ha, rfl⟩)
  have hfp : f (klein p) = 0 := (hf p).mpr (mem_range_self 0)
  have hfq : f (klein q) = 0 := (hf q).mpr (mem_range_self 1)
  have hfr : f (klein r) ≠ 0 := fun h => ht ((hf r).mp h)
  let Q : Fin 3 → ℂ := ![klein p, klein q, klein r]
  have hi : AffineIndependent ℝ Q := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro h
    have hs := Collinear.mem_affineSpan_of_mem_of_ne h (p₁ := klein p) (p₂ := klein q)
      (p₃ := klein r) (by simp) (by simp) (by simp) hpq
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hs
    apply hfr
    rw [← hs, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hfp, hfq]
    ring
  have hSpan : affineSpan ℝ (range Q) = ⊤ :=
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Complex.finrank_real_complex])
  let C := klein '' B.surface.domain
  have hs : range Q ⊆ C := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨p, hline 0, rfl⟩
    · exact ⟨q, hline 1, rfl⟩
    · exact ⟨r, hr, rfl⟩
  have hTop : affineSpan ℝ C = ⊤ := top_le_iff.mp (hSpan ▸ affineSpan_mono ℝ hs)
  have hConv : Convex ℝ C := convex_klein_image B.surface.domain B.surface.domain_convex
  obtain ⟨z, hz⟩ := hConv.interior_nonempty_iff_affineSpan_eq_top.mpr hTop
  obtain ⟨w, _, hw⟩ := interior_subset hz
  refine ⟨w, ?_⟩
  have hPre : klein ⁻¹' C = B.surface.domain := preimage_image_eq _ klein_injective
  rw [← hPre, ← klein_chart_openEmbedding.isOpenMap.preimage_interior_eq_interior_preimage
    klein_chart_openEmbedding.continuous]
  change klein w ∈ interior C
  rwa [hw]

theorem weak_empty_unique (B : BorderedGeometry.{u, v})
    (he : ¬ (interior B.surface.domain).Nonempty) (γ δ : B.curves.Primitive) : γ = δ := by
  apply B.curves.eq_of_axis_range_eq_translated γ δ 1
  change range (B.curves.representative δ).axis = range (B.curves.representative γ).axis
  rw [weak_empty_axis B he, weak_empty_axis B he]

theorem weak_empty_short_card (B : BorderedGeometry.{u, v})
    (he : ¬ (interior B.surface.domain).Nonempty) (T : ℝ) :
    (B.curves.short T).card ≤ 1 :=
  Finset.card_le_one.mpr (fun γ _ δ _ => weak_empty_unique B he γ δ)

theorem weak_empty_boundaries (B : BorderedGeometry.{u, v}) (R : BoundaryRealization B)
    (he : ¬ (interior B.surface.domain).Nonempty) : B.boundaries = 1 := by
  obtain ⟨z, hz⟩ := B.surface.domain_nonempty
  have h : B.surface.project z ∈ intrinsicBoundary B :=
    ⟨z, ⟨subset_closure hz, fun hi => he ⟨z, hi⟩⟩, rfl⟩
  rw [← R.cover] at h
  obtain ⟨j, _⟩ := mem_iUnion.mp h
  have hcard : (Finset.univ : Finset (Fin B.boundaries)).card ≤ 1 :=
    Finset.card_le_one.mpr (fun i _ k _ => R.injective (weak_empty_unique B he _ _))
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact le_antisymm hcard (Nat.succ_le_of_lt (Nat.zero_le j.val |>.trans_lt j.isLt))

theorem weak_empty_perimeter (B : BorderedGeometry.{u, v}) (R : BoundaryRealization B)
    (he : ¬ (interior B.surface.domain).Nonempty) (γ : B.curves.Primitive) :
    boundaryLength R = B.curves.length γ := by
  unfold boundaryLength
  simp_rw [fun j => weak_empty_unique B he (R.curve j) γ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, weak_empty_boundaries B R he, one_smul]

theorem weak_empty_boundary_length (B : BorderedGeometry.{u, v}) (R : BoundaryRealization B)
    (he : ¬ (interior B.surface.domain).Nonempty) (γ : B.curves.Primitive) :
    boundaryLength R ≤ 2 * B.curves.length γ := by
  rw [weak_empty_perimeter B R he γ, two_mul]
  exact le_add_of_nonneg_right (B.curves.representative γ).period_pos.le

end WP.V5.Spectral.RecordsProof
