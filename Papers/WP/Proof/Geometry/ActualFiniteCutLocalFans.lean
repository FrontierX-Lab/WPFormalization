import Papers.WP.Proof.Geometry.RealIncidentLocalFan

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Geometry.CircularSectors WP.Geometry.EuclideanConvexFan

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

/-- Real finite incident-cell fan and actual closed-link chains at EVERY actual-H
vertex, including physical boundary vertices. Ideal neighbors are retained, not lifted. -/
theorem exists_actual_relative_local_fans :
    ∃ G : Finset Γ, 1 ∉ G ∧ ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
      (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
      (∀ t : T, ∃ c ∈ F, ∃ δ : Δ, t.val = axisLift Δ c δ ∧
        ℓ (.inr t) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
      ∃ hcenter : klein o ∈ interior (affineRegion ℓ),
      ∃ hclosure : closure (klein '' D) = affineRegion ℓ,
      ∃ hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ,
      ∃ hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1,
      ∃ _hcompact : IsCompact (affineRegion ℓ),
      ∀ (x : D) (hx : klein x ∈ (affineRegion ℓ).extremePoints ℝ),
        ∃ R : incidentTiles Γ o x.val → ℂ × ℂ,
          R = realIncidentRays Γ C o (pieceDomain_invariant Δ F z)
            ℓ hcenter hclosure hpoint hsub x hx ∧
          (∀ γ, 0 < cross (R γ).1 (R γ).2) ∧
          (∃ ε : ℝ, 0 < ε ∧ ball (klein x) ε ⊆ ball (0 : ℂ) 1 ∧
            (∀ γ : incidentTiles Γ o x.val, ∀ w ∈ ball (klein x) ε,
              w ∈ klein '' ((γ : Γ) • D) ↔ w - klein x ∈ positiveCone (R γ).1 (R γ).2) ∧
            klein '' C ∩ ball (klein x) ε = ⋃ γ : incidentTiles Γ o x.val,
              ball (klein x) ε ∩ klein '' ((γ : Γ) • D)) ∧
          (∀ γ δ : incidentTiles Γ o x.val,
            TransGen (fun a b : incidentTiles Γ o x.val =>
              ((sphere (0 : ℂ) 1 ∩ positiveCone (R a).1 (R a).2) ∩
                (sphere (0 : ℂ) 1 ∩ positiveCone (R b).1 (R b).2)).Nonempty) γ δ) ∧
          (x.val ∈ interior C → (⋃ γ : incidentTiles Γ o x.val,
            positiveCone (R γ).1 (R γ).2) = univ) ∧
          (x.val ∈ frontier C → ∃ L : ℂ →L[ℝ] ℝ, L (klein o - klein x) < 0 ∧
            (⋃ γ : incidentTiles Γ o x.val, positiveCone (R γ).1 (R γ).2) = {v | L v ≤ 0}) := by
  classical
  obtain ⟨G, hG, ℓ, hcenter, hseam, hphys, hclosure, _hn, _hcycle,
    _label, _hlabelInj, _hlabel, _mate, _hinvol, _hfixed, _hpair⟩ :=
    exists_actual_relative_side_mates Δ F z hz hf hs hd
  have hpoint : ∀ x : ℍ, x ∈ D ↔ klein x ∈ affineRegion ℓ := by
    have hpre := klein_chart_openEmbedding.isOpenMap.preimage_closure_image klein_injective
      continuous_klein D (fundamentalDomain_closed Γ C o (pieceDomain_closed Δ F z))
    intro x
    constructor
    · intro hx
      rw [← hclosure]
      exact subset_closure ⟨x, hx, rfl⟩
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
  refine ⟨G, hG, ℓ, hseam, hphys, hcenter, hclosure, hpoint, hsub, hcompact, ?_⟩
  intro x hx
  let R := realIncidentRays Γ C o (pieceDomain_invariant Δ F z)
    ℓ hcenter hclosure hpoint hsub x hx
  refine ⟨R, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact realIncidentRays_cross_pos Γ C o (pieceDomain_invariant Δ F z)
      ℓ hcenter hclosure hpoint hsub hcompact x hx
  · exact exists_real_incident_common_chart_radius Γ C o (pieceDomain_invariant Δ F z)
      ℓ hcenter hclosure hpoint hsub hcompact x hx
  · intro γ δ
    exact real_incident_unitLink_chain Γ C o (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) ℓ hcenter hclosure hpoint hsub hcompact
      (pieceDomain_geodesicallyConvex Δ F z) ho
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) x hx γ δ
  · exact realIncidentCones_cover_of_interior Γ C o (pieceDomain_invariant Δ F z)
      ℓ hcenter hclosure hpoint hsub hcompact x hx
  · exact realIncidentCones_halfplane Γ C o (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) ℓ hcenter hclosure hpoint hsub hcompact
      (pieceDomain_geodesicallyConvex Δ F z) ho
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) x hx

end WP.Geometry.HyperbolicModel.FiniteCut
