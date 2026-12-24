import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualExtendedWaistEnd
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.ConvexCoreTruncation

/-! At a short actual boundary the whole original parabolic quarter region
is on the core side. Its complement together with the attached funnel
leaves a genuine compact part of the same source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut
open Axial Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.V5.Stage1.CoreDoubleSeam

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)

include hInv hc hconv hgeo ho hOne hi in
/-- Every actual projected wall point admits a preimage on the marked lift
in its quarter displacement tube. -/
theorem actual_short_core_frontier_mem_waist_tube
    (hSmall : translationLength (γ : SL(2, ℝ)) < 1 / 2) :
    OrbitSurface.projection Γ '' frontier C ⊆
      OrbitSurface.projection Γ '' displacementRegion γ (1 / 4) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((boundaryWall_union C hgeo).symm ▸ hz)
  obtain ⟨g,hg⟩ := unique_actual_wall_is_translate Γ C hInv hc hconv hgeo o ho hOne i j
  have hz' : z ∈ (fun x : ℍ => (g : SL(2, ℝ)) • x) '' i.val := by
    change z ∈ (wallTranslate Γ C hInv g i).val
    rwa [hg]
  obtain ⟨x,hx,rfl⟩ := hz'
  obtain ⟨t,rfl⟩ := hi.symm ▸ hx
  refine ⟨_,?_ ,(OrbitSurface.projection_smul Γ g _).symm⟩
  change dist (hyperbolicAxis γ hγ t) ((γ : SL(2, ℝ)) • hyperbolicAxis γ hγ t) < _
  rw [hyperbolicAxis_translates, (isometry_hyperbolicAxis _ hγ).dist_eq,Real.dist_eq,
    show t - (t + translationLength (γ : SL(2, ℝ))) = -translationLength (γ : SL(2, ℝ)) by ring,
    abs_neg, abs_of_pos (translationLength_pos _ hγ)]
  norm_num only [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
  exact hSmall

private theorem nonempty_parabolic_displacement
    (P A : SL(2, ℝ)) (q e : ℝ) (he : 0 < e)
    (hform : WP.Geometry.HyperbolicMargulis.inFrame P A = unipotent q ∨
      WP.Geometry.HyperbolicMargulis.inFrame P A = -unipotent q) :
    (displacementRegion A e).Nonempty := by
  rw [displacementRegion_horoball P A q e he hform]
  let h := |q| / (2 * Real.sinh e)
  let z : ℍ := ⟨⟨0,max h 0 + 1⟩,by exact add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one⟩
  have hz : z ∈ horoball q e := by
    change h < max h 0 + 1
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  exact ⟨P • z,z,hz,rfl⟩

include hInv hc hconv hgeo ho hOne hi in
/-- Genuine primitive cusp horoballs stay in the actual core at the fixed
quarter cutoff for all sufficiently short original physical walls. -/
theorem actual_parabolic_quarter_inside_short_wall_core
    (hSmall : translationLength (γ : SL(2, ℝ)) < 1 / 2)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤) :
    parabolicThinPart Γ (1 / 4) ⊆ interior (imageDomain Γ C) := by
  obtain ⟨e,he,heQ,_,_,hCore⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  have hWall :=
    actual_short_core_frontier_mem_waist_tube Γ C hInv hc hconv hgeo o ho hOne γ hγ i hi hSmall
  have hDisjoint := actual_narrow_hyperbolic_end_disjoint_parabolic_thin Γ γ hγ (1 / 4) le_rfl
  have hAll (β : Γ) (hβ : β ∈ primitiveParabolics Γ) :
      displacementRegion β (1 / 4) ⊆ interior C := by
    obtain ⟨P,q,hq,hform⟩ := exists_nonzero_parabolic_frame Γ β hβ
    have hPre := parabolic_displacement_preconnected P β q (1 / 4) hq (by norm_num) hform
    obtain ⟨y,hy⟩ := nonempty_parabolic_displacement P β q e he hform
    have hyD : y ∈ displacementRegion β (1 / 4) :=
      (show dist y ((β : SL(2, ℝ)) • y) < 2 * e from hy).trans
        (mul_lt_mul_of_pos_left heQ (by norm_num))
    have hyImg : OrbitSurface.projection Γ y ∈ interior (imageDomain Γ C) :=
      hCore ⟨y,rfl,β,hβ.1,hβ.2.1,hy⟩
    have hyC : y ∈ interior C := by
      have hE := preimage_interior Γ C hInv
      rw [← hE]
      exact hyImg
    have hSub : displacementRegion β (1 / 4) ⊆ (frontier C)ᶜ := by
      intro z hz hf
      have hzP : OrbitSurface.projection Γ z ∈ parabolicThinPart Γ (1 / 4) :=
        ⟨z,rfl,β,hβ.1,hβ.2.1,hz⟩
      exact disjoint_left.mp hDisjoint (hWall ⟨z,hf,rfl⟩) hzP
    have hSides : (frontier C)ᶜ = interior C ∪ Cᶜ := by
      rw [compl_frontier_eq_union_interior,hc.isOpen_compl.interior_eq]
    rw [hSides] at hSub
    have hD : Disjoint (interior C) Cᶜ := disjoint_compl_right.mono_left interior_subset
    rcases hPre.subset_or_subset isOpen_interior hc.isOpen_compl hD hSub with h | h
    · exact h
    · exact False.elim ((h hyD) (interior_subset hyC))
  intro p hp
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  obtain ⟨β,hβ,hz⟩ := exists_primitive_small_mover_at_lift Γ (1 / 4) z hp
  have h := hAll β hβ hz
  rw [← preimage_interior Γ C hInv] at h
  exact h

end WP.V5.Spectral.SchulzeExact
