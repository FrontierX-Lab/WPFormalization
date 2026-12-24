import Papers.WP.Proof.Geometry.ActualFiniteCutJointTruncation
import Papers.WP.Proof.Geometry.ActualFiniteCutDepthPair

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut
open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (δ : ℝ)

/-- The true upstairs SAME-depth domain.  No disk or convexity is built into this definition. -/
def relativeFiniteCutTruncatedDomain : Set ℍ :=
  relativeFiniteCutDomain Δ F z hz hf ∩
    OrbitSurface.projection (pieceGroup Δ F z) ⁻¹'
      deepParabolicTruncation (pieceGroup Δ F z) δ

/-- Exact whole-preimage membership of the original intrinsic auxiliary core. -/
theorem finiteCut_depth_core_orbit_iff (x : ℍ) :
    OrbitSurface.projection (pieceGroup Δ F z) x ∈
      Subtype.val '' finiteCutDepthCore Δ F z hz hf hs hd δ ↔
        x ∈ pieceDomain Δ F z ∧ OrbitSurface.projection (pieceGroup Δ F z) x ∈
          deepParabolicTruncation (pieceGroup Δ F z) δ := by
  constructor
  · rintro ⟨p, hpK, hpx⟩
    refine ⟨?_, ?_⟩
    · apply (preimage_imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z)
        (pieceDomain_invariant Δ F z)).subset
      change OrbitSurface.projection (pieceGroup Δ F z) x ∈ imageDomain _ _
      rw [← hpx]
      exact p.property
    · change p.val ∈ deepParabolicTruncation (pieceGroup Δ F z) δ at hpK
      rwa [← hpx]
  · rintro ⟨hxC, hxdeep⟩
    exact ⟨⟨OrbitSurface.projection (pieceGroup Δ F z) x, ⟨x, hxC, rfl⟩⟩, hxdeep, rfl⟩

/-- The ENTIRE truncated region is exactly a compact Dirichlet lift, not merely
contained in an image of a compact set. -/
theorem relativeFiniteCutTruncatedDomain_eq_lift :
    relativeFiniteCutTruncatedDomain Δ F z hz hf δ =
      dirichletLift (pieceGroup Δ F z) (finiteCutInteriorCoreCenter Δ F z hz hf)
        (Subtype.val '' finiteCutDepthCore Δ F z hz hf hs hd δ) := by
  ext x
  change ((x ∈ dirichletCell _ _ ∧ x ∈ pieceDomain Δ F z) ∧
    OrbitSurface.projection (pieceGroup Δ F z) x ∈ deepParabolicTruncation _ δ) ↔ _
  rw [dirichletLift, mem_inter_iff, mem_preimage, finiteCut_depth_core_orbit_iff]
  exact and_assoc

variable (hδ : 0 < δ) (hδe : δ ≤ finiteCutCoreDepth Δ F z hz)

include hs hd hδ hδe in
/-- Compactness comes from the proved same-Q depth homeomorphism and the hf-free
compact Dirichlet-lift theorem.  Whole-Γ area finiteness is absent. -/
theorem relativeFiniteCutTruncatedDomain_compact :
    IsCompact (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) := by
  rw [relativeFiniteCutTruncatedDomain_eq_lift Δ F z hz hf hs hd]
  exact isCompact_dirichletLift _ _ _
    ((finiteCutDepthCore_compact Δ F z hz hf hs hd δ hδ hδe).image continuous_subtype_val)

/-- The literal original projection, restricted to the entire true δ region. -/
def relativeTruncatedCoreProjection :
    C(relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
      finiteCutDepthCore Δ F z hz hf hs hd δ) where
  toFun x := ⟨⟨OrbitSurface.projection (pieceGroup Δ F z) x.val,
    ⟨x.val, x.property.1.2, rfl⟩⟩, x.property.2⟩
  continuous_toFun := by
    exact (((OrbitSurface.continuous_projection (pieceGroup Δ F z)).comp
      continuous_subtype_val).subtype_mk _).subtype_mk _

@[simp] theorem relativeTruncatedCoreProjection_coe
    (x : relativeFiniteCutTruncatedDomain Δ F z hz hf δ) :
    (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x).val.val =
      OrbitSurface.projection (pieceGroup Δ F z) x.val := rfl

theorem relativeTruncatedCoreProjection_surjective :
    Function.Surjective (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ) := by
  intro p
  obtain ⟨x, hx⟩ := fundamentalProjection_surjective (pieceGroup Δ F z) (pieceDomain Δ F z)
    (finiteCutInteriorCoreCenter Δ F z hz hf) (pieceDomain_invariant Δ F z) p.val
  have hval : OrbitSurface.projection (pieceGroup Δ F z) x.val = p.val.val :=
    congrArg Subtype.val hx
  refine ⟨⟨x.val, x.property, ?_⟩, ?_⟩
  · change OrbitSurface.projection (pieceGroup Δ F z) x.val ∈ deepParabolicTruncation _ δ
    rw [hval]
    exact p.property
  · apply Subtype.ext
    exact hx

/-- Project from the SAME δ domain into Kδ and apply the inverse of the exact
already constructed Ke≃Kδ homeomorphism, keeping the ORIGINAL Ke target. -/
def relativeTruncatedToOriginalCore :
    C(relativeFiniteCutTruncatedDomain Δ F z hz hf δ, finiteCutCompactCore Δ F z hz) where
  toFun x := (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm
    (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x)
  continuous_toFun :=
    (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm.continuous.comp
      (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ).continuous

@[simp] theorem relativeTruncatedToOriginalCore_coe
    (x : relativeFiniteCutTruncatedDomain Δ F z hz hf δ) :
    (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe x).val.val =
      (finiteCutDepthAmbientHomeomorph Δ F z hz hf δ hδ hδe).symm
        (OrbitSurface.projection (pieceGroup Δ F z) x.val) := rfl

theorem relativeTruncatedToOriginalCore_surjective :
    Function.Surjective (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe) :=
  (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm.surjective.comp
    (relativeTruncatedCoreProjection_surjective Δ F z hz hf hs hd δ)

/-- This true continuous onto map is a TOPOLOGICAL quotient map by proved compactness.
No disk parameter, CW or unproved topology field is used. -/
theorem relativeTruncatedToOriginalCore_quotient :
    IsQuotientMap (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe) := by
  let _ : CompactSpace (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) :=
    isCompact_iff_compactSpace.mp
      (relativeFiniteCutTruncatedDomain_compact Δ F z hz hf hs hd δ hδ hδe)
  exact (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe).continuous.isClosedMap
    |>.isQuotientMap (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe).continuous
      (relativeTruncatedToOriginalCore_surjective Δ F z hz hf hs hd δ hδ hδe)

/-- Exactly the original Γ orbit fibers; the transported core map adds no identifications. -/
theorem relativeTruncatedToOriginalCore_fiber
    (x y : relativeFiniteCutTruncatedDomain Δ F z hz hf δ) :
    relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe x =
      relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe y ↔
        ∃ a : pieceGroup Δ F z, a • x.val = y.val := by
  rw [← OrbitSurface.projection_eq_iff]
  constructor
  · intro h
    have hp := (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm.injective h
    exact congrArg (fun p => p.val.val) hp
  · intro h
    apply congrArg (finiteCutDepthPairHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm
    apply Subtype.ext
    exact Subtype.ext h

/-- The original physical points are unchanged even after transport back to Ke. -/
theorem relativeTruncatedToOriginalCore_physical
    (x : relativeFiniteCutTruncatedDomain Δ F z hz hf δ)
    (hx : x.val ∈ frontier (pieceDomain Δ F z)) :
    (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe x).val.val =
      OrbitSurface.projection (pieceGroup Δ F z) x.val := by
  have hb : (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x).val ∈
      boundary (pieceGroup Δ F z) (pieceDomain Δ F z) := by
    change OrbitSurface.projection (pieceGroup Δ F z) x.val ∈
      frontier (imageDomain (pieceGroup Δ F z) (pieceDomain Δ F z))
    rw [← mem_preimage, preimage_frontier _ _ (pieceDomain_invariant Δ F z)]
    exact hx
  have he : (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe x).val =
      (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x).val := by
    change (finiteCutDepthQuotientHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm
      (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x).val = _
    apply (finiteCutDepthQuotientHomeomorph Δ F z hz hf hs hd δ hδ hδe).injective
    rw [Homeomorph.apply_symm_apply,
      finiteCutDepthQuotientHomeomorph_boundary_fixed Δ F z hz hf hs hd δ hδ hδe _ hb]
  exact congrArg Subtype.val he

/-- Pointwise signed-cusp triangle for every actual δ-circle representative.
The cusp coordinate is the parent's original class frame and signed period. -/
theorem relativeTruncatedToOriginalCore_horocycle
    (c : ParabolicCuspClass (pieceGroup Δ F z))
    (u : AddCircle (cuspClassShift (pieceGroup Δ F z) c))
    (x : relativeFiniteCutTruncatedDomain Δ F z hz hf δ)
    (hx : (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x).val =
      finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u) :
    (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe x).val =
      finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
        (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u := by
  change (finiteCutDepthQuotientHomeomorph Δ F z hz hf hs hd δ hδ hδe).symm
    (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x).val = _
  rw [hx, finiteCutDepthQuotientHomeomorph_symm_horocycle]

/-- Every point of every original signed cusp circle has a genuine representative
in the true δ domain, with the same transported e-circle image. -/
theorem relativeTruncatedToOriginalCore_horocycle_lifts
    (c : ParabolicCuspClass (pieceGroup Δ F z))
    (u : AddCircle (cuspClassShift (pieceGroup Δ F z) c)) :
    ∃ x : relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
      (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x).val =
        finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u ∧
      (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe x).val =
        finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
          (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u := by
  let p : finiteCutDepthCore Δ F z hz hf hs hd δ :=
    ⟨finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u,
      finiteCutDepthHorocycle_mem Δ F z hz hf hs hd δ hδ hδe c u⟩
  obtain ⟨x, hx⟩ := relativeTruncatedCoreProjection_surjective Δ F z hz hf hs hd δ p
  have hp := congrArg Subtype.val hx
  exact ⟨x, hp, relativeTruncatedToOriginalCore_horocycle Δ F z hz hf hs hd δ hδ hδe c u x hp⟩

open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis Axial.AxisClassification

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- The SAME one polygon/family/δ now simultaneously carries the exact all-cap cut,
actual cut arcs, and the real original-Ke quotient projection and marked-circle triangles.
The compact nonconvex region is not asserted to be a Jordan disk. -/
theorem exists_actual_joint_truncated_core_geometry (σ : ℝ) (hσ : 0 < σ) :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
      ∃ hcenter : klein o ∈ interior (affineRegion ℓ),
      ∃ hclosure : closure (klein '' D) = affineRegion ℓ,
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ t : T, ∃ c ∈ F, ∃ δ : Δ, t.val = axisLift Δ c δ ∧
          ℓ (.inr t) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        3 ≤ (affineVertices ℓ).card ∧
        StrictConvexCycle (orderedAffineVertex ℓ (klein o) hcenter) ∧
        ∃ label : Fin (affineVertices ℓ).card → (G ⊕ T), Function.Injective label ∧
          (∀ i, (ℓ (label i)).contLinear ≠ 0 ∧ affineContact ℓ (label i) =
            segment ℝ (orderedAffineVertex ℓ (klein o) hcenter i)
              (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i))) ∧
          ∃ hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ,
          ∃ hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1,
          ∃ hcompact : IsCompact (affineRegion ℓ),
          ∃ H : Quotient (realKleinSideGluingSetoid Γ o ℓ hcenter) ≃ₜ
              (finiteCutQuotientSurface Δ hf F hs hd z hz).Point,
            H = realKleinSideGluingHomeomorph Γ C o ℓ hcenter hpoint
              (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) hclosure hsub hcompact
              (pieceDomain_geodesicallyConvex Δ F z)
              (component_subset_interior_domain Δ F z
                (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
              (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) ∧
            (∀ w : realKleinRegion ℓ,
              H (Quotient.mk (realKleinSideGluingSetoid Γ o ℓ hcenter) w) =
                (finiteCutQuotientSurface Δ hf F hs hd z hz).project
                  ((realKleinDomainHomeomorph Γ C o ℓ hpoint).symm w).val) ∧
            (∀ i, (∃ t : T, label i = .inr t) →
              let p := orderedAffineVertex ℓ (klein o) hcenter
              let next := finRotate (affineVertices ℓ).card
              segment ℝ (p i) (p (next i)) ⊆ klein '' (frontier C ∩ D) ∧
              segment ℝ (p i) (p (next i)) ⊆
                klein '' relativeFiniteCutCoreLift Δ F z hz hf ∧
              ‖p i‖ < 1 ∧ ‖p (next i)‖ < 1) ∧
            (∀ q : Quotient (realKleinSideGluingSetoid Γ o ℓ hcenter),
              q ∈ kleinMarkedFreeSideBoundary Γ o ℓ hcenter (fun i => ∃ t : T, label i = .inr t) ↔
                H q ∈ boundary Γ C) ∧
            ∃ (γ : MixedIdealIndex ℓ (klein o) hcenter → Γ)
      (P : MixedIdealIndex ℓ (klein o) hcenter → SL(2, ℝ))
      (q Y : MixedIdealIndex ℓ (klein o) hcenter → ℝ),
      (∀ i, γ i ∈ relativeMeetingPrimitiveFinset Δ F z hz hf hs hd ∧
        γ i ∈ primitiveParabolics Γ ∧ q i ≠ 0 ∧
        (inFrame (P i) (γ i) = unipotent (q i) ∨
          inFrame (P i) (γ i) = -unipotent (q i)) ∧
        orderedAffineVertex ℓ (klein o) hcenter i =
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I) ∧
      (∀ i, 0 < Y i ∧ mixedIdealLeft ℓ (klein o) hcenter i (P i) <
        mixedIdealRight ℓ (klein o) hcenter i (P i) ∧
        ∀ x : ℍ, Y i < ((P i)⁻¹ • x).im →
          (x ∈ D ↔ mixedIdealLeft ℓ (klein o) hcenter i (P i) ≤ ((P i)⁻¹ • x).re ∧
            ((P i)⁻¹ • x).re ≤ mixedIdealRight ℓ (klein o) hcenter i (P i))) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < σ ∧ δ < finiteCutCoreDepth Δ F z hz ∧ δ < 1 / 8 ∧
        (∀ i, Y i < actualHorocycleHeight (q i) δ) ∧
        (∀ i, ∀ x : ℍ, actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im →
          (x ∈ D ↔ mixedIdealLeft ℓ (klein o) hcenter i (P i) ≤ ((P i)⁻¹ • x).re ∧
            ((P i)⁻¹ • x).re ≤ mixedIdealRight ℓ (klein o) hcenter i (P i))) ∧
        (∀ i, Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
          (mixedIdealForbidden ℓ (klein o) hcenter i)) ∧
        Pairwise (fun i j =>
          Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
            (actualClosedCuspCap (P j) (actualHorocycleHeight (q j) δ))) ∧
        D ∩ (OrbitSurface.projection Γ ⁻¹' deepParabolicTruncation Γ δ) =
          D \ ⋃ i : MixedIdealIndex ℓ (klein o) hcenter,
            {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im} ∧
        (∀ hδn : 0 < δ, ∀ hδen : δ ≤ finiteCutCoreDepth Δ F z hz,
          IsCompact (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ∧
          IsQuotientMap (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen) ∧
          (∀ x : relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
            x.val ∈ frontier C →
              (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen x).val.val =
                OrbitSurface.projection Γ x.val) ∧
          ∀ c : ParabolicCuspClass Γ, ∀ u : AddCircle (cuspClassShift Γ c),
            ∃ x : relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
              (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ x).val =
                finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδn hδen c u ∧
              (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen x).val =
                finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
                  (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u) ∧
        ∀ i : MixedIdealIndex ℓ (klein o) hcenter, ∀ hq : q i ≠ 0, ∀ hδ : 0 < δ,
          let A := framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
            (actualHorocycleHeight_pos (q i) δ hq hδ)
            (mixedIdealLeft ℓ (klein o) hcenter i (P i))
            (mixedIdealRight ℓ (klein o) hcenter i (P i))
          IsClosedEmbedding A ∧
            range A = D ∩ {x : ℍ | ((P i)⁻¹ • x).im = actualHorocycleHeight (q i) δ} ∧
            ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → A t ∈ interior D := by
  obtain ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, H, hH, htriangle, hfinite, hpair,
    γ, P, q, Y, hframe, hY, δ, hδn, hδσ, hδe, hδsmall, hhigh, hstrip, havoid,
    hdisj, hcut, harcs⟩ := exists_actual_joint_mixed_truncation Δ F z hz hf hs hd σ hσ
  refine ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, H, hH, htriangle, hfinite, hpair,
    γ, P, q, Y, hframe, hY, δ, hδn, hδσ, hδe, hδsmall, hhigh, hstrip, havoid,
    hdisj, hcut, ?_, harcs⟩
  intro ha hb
  exact ⟨relativeFiniteCutTruncatedDomain_compact Δ F z hz hf hs hd δ ha hb,
    relativeTruncatedToOriginalCore_quotient Δ F z hz hf hs hd δ ha hb,
    relativeTruncatedToOriginalCore_physical Δ F z hz hf hs hd δ ha hb,
    relativeTruncatedToOriginalCore_horocycle_lifts Δ F z hz hf hs hd δ ha hb⟩

end WP.Geometry.HyperbolicModel.FiniteCut
