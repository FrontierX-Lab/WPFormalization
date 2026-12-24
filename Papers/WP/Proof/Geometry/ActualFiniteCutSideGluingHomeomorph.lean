import Papers.WP.Proof.Geometry.RealKleinSideGluingTopology

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- SAME original AreaQ restricted projection is continuous, closed, onto and QUOTIENT.
The hf-free locally finite original Dirichlet projection theorem supplies topology. -/
theorem actualQ_restricted_projection_properties :
    Continuous (fun x : D => (finiteCutQuotientSurface Δ hf F hs hd z hz).project x.val) ∧
    IsClosedMap (fun x : D => (finiteCutQuotientSurface Δ hf F hs hd z hz).project x.val) ∧
    Function.Surjective
      (fun x : D => (finiteCutQuotientSurface Δ hf F hs hd z hz).project x.val) ∧
    IsQuotientMap (fun x : D => (finiteCutQuotientSurface Δ hf F hs hd z hz).project x.val) := by
  have he : (fun x : D => (finiteCutQuotientSurface Δ hf F hs hd z hz).project x.val) =
      fundamentalProjection Γ C o := by
    funext x
    apply Subtype.ext
    exact finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x x.property.2
  rw [he]
  exact ⟨continuous_fundamentalProjection Γ C o,
    fundamentalProjection_closed Γ C o (pieceDomain_invariant Δ F z),
    fundamentalProjection_surjective Γ C o (pieceDomain_invariant Δ F z),
    fundamentalProjection_quotient Γ C o (pieceDomain_invariant Δ F z)⟩

/-- The actual selected finite partial cyclic maps on P intersect OPEN disk have a
true TOPOLOGICAL quotient homeomorphic to SAME AreaQ, descending the SAME projection. -/
theorem exists_actual_relative_topological_gluing :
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
          (∀ u v : realKleinRegion ℓ, realKleinSideStep Γ o ℓ hcenter u v ↔
            ∃ i, ∃ a : G, label i = .inl a ∧
              u.val ∈ segment ℝ (orderedAffineVertex ℓ (klein o) hcenter i)
                (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i)) ∧
              v.val = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
                ((a.val⁻¹ : Γ) : SL(2, ℝ))) u.val) ∧
          ∃ H : Quotient (realKleinSideGluingSetoid Γ o ℓ hcenter) ≃ₜ
              (finiteCutQuotientSurface Δ hf F hs hd z hz).Point,
            H = realKleinSideGluingHomeomorph Γ C o ℓ hcenter hpoint
              (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
              hclosure hsub hcompact (pieceDomain_geodesicallyConvex Δ F z)
              (component_subset_interior_domain Δ F z
                (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
              (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) ∧
            ∀ w : realKleinRegion ℓ,
              H (Quotient.mk (realKleinSideGluingSetoid Γ o ℓ hcenter) w) =
                (finiteCutQuotientSurface Δ hf F hs hd z hz).project
                  ((realKleinDomainHomeomorph Γ C o ℓ hpoint).symm w).val := by
  classical
  obtain ⟨G, hG, ℓ, hcenter, hseam, hphysical, hclosure, hn, hcycle,
    label, hlabelInj, hlabel, _hcontact, hstep, _hvertex, _hall⟩ :=
    exists_actual_relative_gluing_presentation Δ F z hz hf hs hd
  have hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ := by
    have hpre := klein_chart_openEmbedding.isOpenMap.preimage_closure_image klein_injective
      continuous_klein D (fundamentalDomain_closed Γ C o (pieceDomain_closed Δ F z))
    intro x
    constructor
    · intro hx; rw [← hclosure]; exact subset_closure ⟨x, hx, rfl⟩
    · intro hx
      have hp : x ∈ klein ⁻¹' closure (klein '' D) := hclosure.symm ▸ hx
      rwa [hpre] at hp
  have hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1 := by
    rw [← hclosure]
    apply closure_minimal ?_ isClosed_closedBall
    rintro _ ⟨x, _hx, rfl⟩
    apply ball_subset_closedBall
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x
  have hcompact : IsCompact (affineRegion ℓ) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_affineRegion ℓ) hsub
  have ho : o ∈ interior C := component_subset_interior_domain Δ F z
    (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf)
  let e := realKleinDomainHomeomorph Γ C o ℓ hpoint
  let H := realKleinSideGluingHomeomorph Γ C o ℓ hcenter hpoint
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) hclosure hsub hcompact
    (pieceDomain_geodesicallyConvex Δ F z) ho
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
  refine ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, ?_, H, rfl, ?_⟩
  · intro u v
    constructor
    · intro huv
      have hreal := (realSideStep_iff_klein Γ C o ℓ hcenter hpoint (e.symm u) (e.symm v)).mpr
        (by simpa only [e, Homeomorph.apply_symm_apply] using huv)
      obtain ⟨i, a, hi, hx, hy⟩ := (hstep (e.symm u) (e.symm v)).mp hreal
      have hxu : klein (e.symm u) = u.val := realKleinDomainHomeomorph_symm_coe Γ C o ℓ hpoint u
      have hyv : klein (e.symm v) = v.val := realKleinDomainHomeomorph_symm_coe Γ C o ℓ hpoint v
      refine ⟨i, a, hi, hxu ▸ hx, ?_⟩
      rw [← hxu, kleinAction_klein, ← hyv, hy]
      rfl
    · rintro ⟨i, a, hi, hx, hy⟩
      have hcontact : closedRelativeDeckContact Γ o ℓ a.val = segment ℝ
          (orderedAffineVertex ℓ (klein o) hcenter i)
          (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card i)) := by
        rw [← (hlabel i).2]
        ext w
        simp only [closedRelativeDeckContact, affineContact, hi, hseam a,
          kleinComparisonAffine_apply]
      exact ⟨i, a.val, fun he => hG (he ▸ a.property), hcontact, hx, hy⟩
  · intro w
    change realKleinSideGluingHomeomorph Γ C o ℓ hcenter hpoint
      (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) hclosure hsub hcompact
      (pieceDomain_geodesicallyConvex Δ F z) ho
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) _ = _
    rw [realKleinSideGluingHomeomorph_mk]
    apply Subtype.ext
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _ (e.symm w).property.2]
    rfl

end WP.Geometry.HyperbolicModel.FiniteCut
