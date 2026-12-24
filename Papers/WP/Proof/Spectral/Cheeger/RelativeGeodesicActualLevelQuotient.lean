import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualLevelLocalConnected
import Papers.WP.Proof.External.Classical.CompactRelativeLevelComponents

/-! Finite components for the original compact regular level in the intrinsic quotient. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff UpperHalfPlane MatrixGroups

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel Axial ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Task2.CriticalMoving

/-- Local connectedness descends along the original open quotient projection
restricted to the actual regular level on its closed convex carrier. -/
theorem locallyConnectedSpace_actual_quotient_regular_level (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (C : Set ℍ) (o : ℍ)
    (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (u : Space Γ C → ℝ) (f : ℂ → ℝ) (r : ℝ)
    (hf : ContDiffOn ℝ ∞ f ActualPDE.upperHalfPlaneSet)
    (hreg : RegularRelativeLevel C f r)
    (hφ : ∀ x : C, f (x.val : ℂ) = u (restrictedProjection Γ C x)) :
    LocallyConnectedSpace {q : Space Γ C | u q = r} := by
  let S : Set ℍ := {w ∈ C | f (w : ℂ) = r}
  let L : Set (Space Γ C) := {q | u q = r}
  let Q : Set (OrbitSurface Γ) := Subtype.val '' L
  have hpre : OrbitSurface.projection Γ ⁻¹' Q = S := by
    ext x
    constructor
    · rintro ⟨q, hq, he⟩
      have hx : x ∈ C := by
        rw [← preimage_imageDomain Γ C hInv]
        change OrbitSurface.projection Γ x ∈ imageDomain Γ C
        rw [← he]
        exact q.property
      have hp : restrictedProjection Γ C ⟨x, hx⟩ = q := Subtype.ext he.symm
      exact ⟨hx, (hφ ⟨x, hx⟩).trans (hp.symm ▸ hq)⟩
    · rintro ⟨hx, h⟩
      exact ⟨restrictedProjection Γ C ⟨x, hx⟩, (hφ ⟨x, hx⟩).symm.trans h, rfl⟩
  let hk : S ≃ₜ klein '' S := klein_chart_openEmbedding.isEmbedding.homeomorphImage S
  let : LocallyConnectedSpace (klein '' S) :=
    locallyConnectedSpace_actual_klein_regular_level C o hc hconv ho hgeo f r hf hreg
  let : LocallyConnectedSpace S := hk.symm.isQuotientMap.isCoinducing.locallyConnectedSpace
  let : LocallyConnectedSpace (OrbitSurface.projection Γ ⁻¹' Q) :=
    (Homeomorph.setCongr hpre.symm).isQuotientMap.isCoinducing.locallyConnectedSpace
  let : LocallyConnectedSpace Q :=
    ((OrbitSurface.isOpenQuotientMap_projection Γ).restrictPreimage Q).isQuotientMap.isCoinducing
      |>.locallyConnectedSpace
  let H : L ≃ₜ Q := Topology.IsEmbedding.subtypeVal.homeomorphImage L
  exact H.symm.isQuotientMap.isCoinducing.locallyConnectedSpace

/-- Every compact regular level of the original finite cut has finitely many
connected components in its actual intrinsic topology. -/
theorem finite_components_actual_compact_relative_level
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (u : Space (pieceGroup Δ F z) (pieceDomain Δ F z) → ℝ) (φ : ℂ → ℝ) (r : ℝ)
    (hφ : ContDiffOn ℝ ∞ φ ActualPDE.upperHalfPlaneSet)
    (hproject : ∀ w : ℍ, w ∈ pieceDomain Δ F z →
      φ (w : ℂ) = u ((finiteCutQuotientSurface Δ hf F hs hd z hz).project w))
    (hreg : RegularRelativeLevel (pieceDomain Δ F z) φ r)
    (hcompact : IsCompact {x | u x = r}) :
    Finite (ConnectedComponents {x | u x = r}) := by
  obtain ⟨hI, hc, hconv, ⟨o, ho⟩, hgeo, _⟩ := pieceDomain_geometry Δ F hs hd z hz
  let : CompactSpace {x | u x = r} := isCompact_iff_compactSpace.mp hcompact
  let : LocallyConnectedSpace {x | u x = r} :=
    locallyConnectedSpace_actual_quotient_regular_level _ _ o hI hc hconv ho hgeo u φ r hφ hreg
      (by
        intro w
        refine (hproject w.val w.property).trans ?_
        apply congrArg u
        apply Subtype.ext
        exact finiteCutQuotientSurface_project_value Δ hf F hs hd z hz w.val w.property)
  infer_instance

end WP.Spectral.RelativeGeodesic
