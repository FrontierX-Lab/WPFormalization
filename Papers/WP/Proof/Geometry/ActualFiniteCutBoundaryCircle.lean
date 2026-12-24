import Papers.WP.Proof.Geometry.MixedBoundaryArcFibers

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Filter _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open unitInterval
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Topology.CyclicArcCircle

variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (c : ℂ) (hc : c ∈ interior (affineRegion f))
variable (P : MixedIdealIndex f c hc → SL(2, ℝ)) (q : MixedIdealIndex f c hc → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
variable (hcompact : IsCompact (affineRegion f))
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hpole : ∀ i : MixedIdealIndex f c hc, orderedAffineVertex f c hc i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hstrip : ∀ i : MixedIdealIndex f c hc, ∀ x : ℍ,
  actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im →
    (klein x ∈ affineRegion f ↔ mixedIdealLeft f c hc i (P i) ≤ ((P i)⁻¹ • x).re ∧
      ((P i)⁻¹ • x).re ≤ mixedIdealRight f c hc i (P i)))
variable (havoid : ∀ i : MixedIdealIndex f c hc,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (mixedIdealForbidden f c hc i))
variable (hdisj : Pairwise (fun i k : MixedIdealIndex f c hc => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
variable (B : MixedIdealIndex f c hc → ℝ)
variable (hhigh : ∀ i, B i < actualHorocycleHeight (q i) δ)
variable (hBstrip : ∀ i : MixedIdealIndex f c hc, ∀ x : ℍ, B i < ((P i)⁻¹ • x).im →
    (klein x ∈ affineRegion f ↔ mixedIdealLeft f c hc i (P i) ≤ ((P i)⁻¹ • x).re ∧
      ((P i)⁻¹ • x).re ≤ mixedIdealRight f c hc i (P i)))
variable (A : Set ℍ)
variable (hcut : A = mixedRealPolygon f \ ⋃ i : MixedIdealIndex f c hc,
  {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im})

include hcompact in
/-- The true original cyclic order with exactly the actual ideal corners inserted. -/
theorem mixedBoundaryNext_isCycleOn : (mixedBoundaryNext f c hc).IsCycleOn univ := by
  apply refinedPermutation_isCycleOn
  have hn := three_le_affineVertices f hcompact c hc
  omega

theorem continuous_mixedBoundaryArc (a : MixedBoundaryPiece f c hc) :
    Continuous (mixedBoundaryArc f c hc P q δ hq hδ hsub a) := by
  cases a with
  | inl j => exact continuous_mixedRetainedSideArc f c hc P q δ hq hδ hsub j
  | inr i => exact continuous_framedHorocycleArc _ _ _ _ _

/-- All endpoint joins are actual retained/cut endpoint identities, not a gluing field. -/
theorem mixedBoundaryArc_join (a : MixedBoundaryPiece f c hc) :
    mixedBoundaryArc f c hc P q δ hq hδ hsub a 1 =
      mixedBoundaryArc f c hc P q δ hq hδ hsub (mixedBoundaryNext f c hc a) 0 := by
  classical
  cases a with
  | inl j =>
    rw [mixedBoundaryArc_side]
    erw [mixedRetainedSideArc_one f c hc P q δ hq hδ hsub j]
    change _ = mixedBoundaryArc _ _ _ _ _ _ _ _ _
      (if h : ‖orderedAffineVertex f c hc (finRotate _ j)‖ = 1
        then .inr ⟨finRotate _ j, h⟩ else .inl (finRotate _ j)) 0
    split_ifs with hj
    · rw [mixedBoundaryArc_horocycle]
      simpa only [Equiv.symm_apply_apply,
        show (⟨(0 : ℝ), by norm_num⟩ : unitInterval) = 0 from Subtype.ext (by norm_num)] using
        mixed_ideal_corner_previous_endpoint f c hc P q δ hq hδ hsub ⟨finRotate _ j, hj⟩
    · erw [mixedBoundaryArc_side,
        mixedRetainedSideArc_zero f c hc P q δ hq hδ hsub (finRotate _ j)]
      have hk : ‖orderedAffineVertex f c hc (finRotate _ j)‖ < 1 :=
        (show ‖orderedAffineVertex f c hc (finRotate _ j)‖ ≤ 1 from by
          simpa only [mem_closedBall, dist_zero_right] using
            hsub (orderedAffineVertex_extreme f c hc _).1).lt_of_ne hj
      simpa only [Equiv.symm_apply_apply] using
        mixed_finite_corner_retained_endpoints f c hc P q δ hq hδ hsub (finRotate _ j) hk
  | inr i =>
    simp only [mixedBoundaryNext, refinedPermutation_inr, mixedBoundaryArc_horocycle,
      mixedBoundaryArc_side]
    erw [mixedRetainedSideArc_zero f c hc P q δ hq hδ hsub i]
    exact (mixed_ideal_corner_next_endpoint f c hc P q δ hq hδ hsub i).symm

include hcompact hsub hpole hstrip havoid hdisj hcut in
/-- The complete frontier is exactly the actual refined mixed arc union. -/
theorem mixedBoundaryArc_union_eq_frontier :
    arcUnion (mixedBoundaryArc f c hc P q δ hq hδ hsub) = frontier A := by
  rw [frontier_mixed_cut_eq_sides_and_arcs f hcompact c hc P q δ hq hδ
    hstrip hsub hpole hdisj A hcut]
  simp_rw [← range_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub
    hpole hstrip havoid hdisj A hcut]
  ext x
  simp only [arcUnion, mem_iUnion, mem_union]
  constructor
  · rintro ⟨a, ha⟩
    cases a with
    | inl j => exact Or.inl ⟨j, ha⟩
    | inr i => exact Or.inr ⟨i, ha⟩
  · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
    · exact ⟨.inl j, hj⟩
    · exact ⟨.inr i, hi⟩

/-- The genuine complete frontier circle, built from all proved fibers and joins. -/
def mixedTruncatedFrontierHomeomorph : AddCircle (1 : ℝ) ≃ₜ frontier A := by
  let j : Fin (affineVertices f).card := ⟨0, by
    have hn := three_le_affineVertices f hcompact c hc
    omega⟩
  exact (circleArcHomeomorph (mixedBoundaryNext f c hc)
    (mixedBoundaryNext_isCycleOn f c hc hcompact) (.inl j)
    (mixedBoundaryArc f c hc P q δ hq hδ hsub)
    (continuous_mixedBoundaryArc f c hc P q δ hq hδ hsub)
    (mixedBoundaryArc_join f c hc P q δ hq hδ hsub)
    (mixedBoundaryArc_fibers f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid hdisj
      B hhigh hBstrip A hcut)).trans
    (Homeomorph.setCongr (mixedBoundaryArc_union_eq_frontier f c hc P q δ hq hδ
      hcompact hsub hpole hstrip havoid hdisj A hcut))

include havoid hcut in
/-- The actual original center has an open neighborhood in the cut; this is a proved
strict-height neighborhood, with no retained-body convexity/star-shapedness assumed. -/
theorem mixed_cut_center_mem_interior (o : ℍ) (ho : klein o = c) : o ∈ interior A := by
  have hi (i : MixedIdealIndex f c hc) : ((P i)⁻¹ • o).im < actualHorocycleHeight (q i) δ := by
    by_contra hn
    exact disjoint_left.mp (havoid i)
      (subset_closure ⟨o, le_of_not_gt hn, rfl⟩)
      (Or.inl (Or.inl (mem_singleton_iff.mpr ho)))
  have hpoly : mixedRealPolygon f ∈ 𝓝 o := by
    apply Filter.mem_of_superset
      ((isOpen_interior.preimage continuous_klein).mem_nhds (show klein o ∈
        interior (affineRegion f) from ho.symm ▸ hc))
    exact fun x hx => (interior_subset : interior (affineRegion f) ⊆ affineRegion f) hx
  have hheight (i : MixedIdealIndex f c hc) :
      ∀ᶠ x : ℍ in 𝓝 o, ((P i)⁻¹ • x).im < actualHorocycleHeight (q i) δ :=
    (isOpen_lt (UpperHalfPlane.continuous_im.comp (continuous_const_smul (P i)⁻¹))
      continuous_const).mem_nhds (hi i)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Filter.inter_mem hpoly (eventually_all.mpr hheight))
  intro x hx
  rw [hcut]
  refine ⟨hx.1, ?_⟩
  simpa only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] using fun i => (hx.2 i).le

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut
open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Axial.AxisClassification
open _root_.Topology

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

/-- ONE existing actual tuple and δ retain every Ke/physical/cusp field, now with
proved complete mixed frontier, exact cyclic fibers, actual circle and center interior.
No Jordan fill, disk characteristic or CW structure is assumed or asserted. -/
theorem exists_actual_relative_boundary_circle (σ : ℝ) (hσ : 0 < σ) :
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
        (∀ hqn : ∀ i, q i ≠ 0, ∀ hδn : 0 < δ,
          (∀ j : Fin (affineVertices ℓ).card,
            ‖mixedRetainedSideStart ℓ (klein o) hcenter P q δ hqn hδn j‖ < 1 ∧
            ‖mixedRetainedSideFinish ℓ (klein o) hcenter P q δ hqn hδn j‖ < 1 ∧
            (∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧
              mixedRetainedSideStart ℓ (klein o) hcenter P q δ hqn hδn j =
                AffineMap.lineMap (orderedAffineVertex ℓ (klein o) hcenter j)
                  (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card
                      j)) s ∧
              mixedRetainedSideFinish ℓ (klein o) hcenter P q δ hqn hδn j =
                AffineMap.lineMap (orderedAffineVertex ℓ (klein o) hcenter j)
                  (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card
                      j)) t) ∧
            IsClosedEmbedding (mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub j) ∧
            range (mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub j) =
              mixedRetainedSide ℓ (klein o) hcenter (relativeFiniteCutTruncatedDomain Δ F z hz
                  hf δ) j ∧
            klein '' mixedRetainedSide ℓ (klein o) hcenter (relativeFiniteCutTruncatedDomain Δ F
                z hz hf δ) j =
              segment ℝ (mixedRetainedSideStart ℓ (klein o) hcenter P q δ hqn hδn j)
                (mixedRetainedSideFinish ℓ (klein o) hcenter P q δ hqn hδn j)) ∧
          (∀ k : Fin (affineVertices ℓ).card, ‖orderedAffineVertex ℓ (klein o) hcenter k‖ < 1 →
            mixedRetainedSideFinishPoint ℓ (klein o) hcenter P q δ hqn hδn hsub
              ((finRotate (affineVertices ℓ).card).symm k) =
                mixedRetainedSideStartPoint ℓ (klein o) hcenter P q δ hqn hδn hsub k) ∧
          ∀ i : MixedIdealIndex ℓ (klein o) hcenter,
            mixedRetainedSideFinishPoint ℓ (klein o) hcenter P q δ hqn hδn hsub
              ((finRotate (affineVertices ℓ).card).symm i) =
              framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
                (actualHorocycleHeight_pos (q i) δ (hqn i) hδn)
                (mixedIdealLeft ℓ (klein o) hcenter i (P i))
                (mixedIdealRight ℓ (klein o) hcenter i (P i)) ⟨0, by norm_num⟩ ∧
            mixedRetainedSideStartPoint ℓ (klein o) hcenter P q δ hqn hδn hsub i =
              framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
                (actualHorocycleHeight_pos (q i) δ (hqn i) hδn)
                (mixedIdealLeft ℓ (klein o) hcenter i (P i))
                (mixedIdealRight ℓ (klein o) hcenter i (P i)) ⟨1, by norm_num⟩) ∧
        (∀ hqn : ∀ i, q i ≠ 0, ∀ hδn : 0 < δ,
          (mixedBoundaryNext ℓ (klein o) hcenter).IsCycleOn univ ∧
          (∀ a : MixedBoundaryPiece ℓ (klein o) hcenter,
            Continuous (mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn hδn hsub a) ∧
            mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn hδn hsub a ⟨1, by norm_num⟩ =
              mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn hδn hsub
                (mixedBoundaryNext ℓ (klein o) hcenter a) ⟨0, by norm_num⟩) ∧
          (∀ a b : MixedBoundaryPiece ℓ (klein o) hcenter × unitInterval,
            mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn hδn hsub a.1 a.2 =
              mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn hδn hsub b.1 b.2 →
              WP.Topology.CyclicArcCircle.CyclicFiber
                (mixedBoundaryNext ℓ (klein o) hcenter) a b) ∧
          WP.Topology.CyclicArcCircle.arcUnion (mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn
              hδn hsub) =
            frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ∧
          Nonempty (AddCircle (1 : ℝ) ≃ₜ frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf
              δ)) ∧
          o ∈ interior (relativeFiniteCutTruncatedDomain Δ F z hz hf δ)) ∧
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
    γ, P, q, Y, hframe, hY, δ, hδp, hδσ, hδe, hδsmall, hhigh, hstrip, havoid,
    hdisj, hcut, hcore, hside, harcs⟩ := exists_actual_relative_retained_side_geometry
      Δ F z hz hf hs hd σ hσ
  refine ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, H, hH, htriangle, hfinite, hpair,
    γ, P, q, Y, hframe, hY, δ, hδp, hδσ, hδe, hδsmall, hhigh, hstrip, havoid,
    hdisj, hcut, hcore, hside, ?_, harcs⟩
  intro hqn hδn
  have hD : D = mixedRealPolygon ℓ := Set.ext hpoint
  have hcutMixed : relativeFiniteCutTruncatedDomain Δ F z hz hf δ =
      mixedRealPolygon ℓ \
        ⋃ i : MixedIdealIndex ℓ (klein o) hcenter,
          {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im} := by
    change D ∩ (OrbitSurface.projection Γ ⁻¹' deepParabolicTruncation Γ δ) = _
    rw [hcut, hD]
  have hstripMixed (i : MixedIdealIndex ℓ (klein o) hcenter) (x : ℍ)
      (hx : actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im) :
      klein x ∈ affineRegion ℓ ↔
        mixedIdealLeft ℓ (klein o) hcenter i (P i) ≤ ((P i)⁻¹ • x).re ∧
          ((P i)⁻¹ • x).re ≤ mixedIdealRight ℓ (klein o) hcenter i (P i) :=
    (hpoint x).symm.trans (hstrip i x hx)
  have hBstrip (i : MixedIdealIndex ℓ (klein o) hcenter) (x : ℍ)
      (hx : Y i < ((P i)⁻¹ • x).im) :
      klein x ∈ affineRegion ℓ ↔
        mixedIdealLeft ℓ (klein o) hcenter i (P i) ≤ ((P i)⁻¹ • x).re ∧
          ((P i)⁻¹ • x).re ≤ mixedIdealRight ℓ (klein o) hcenter i (P i) :=
    (hpoint x).symm.trans ((hY i).2.2 x hx)
  have hpole (i : MixedIdealIndex ℓ (klein o) hcenter) := (hframe i).2.2.2.2
  refine ⟨mixedBoundaryNext_isCycleOn ℓ (klein o) hcenter hcompact, ?_,
    mixedBoundaryArc_fibers ℓ (klein o) hcenter P q δ hqn hδn hcompact hsub hpole
      hstripMixed havoid hdisj Y hhigh hBstrip _ hcutMixed,
    mixedBoundaryArc_union_eq_frontier ℓ (klein o) hcenter P q δ hqn hδn hcompact hsub
      hpole hstripMixed havoid hdisj _ hcutMixed,
    ⟨mixedTruncatedFrontierHomeomorph ℓ (klein o) hcenter P q δ hqn hδn hcompact hsub
      hpole hstripMixed havoid hdisj Y hhigh hBstrip _ hcutMixed⟩, ?_⟩
  · intro a
    exact ⟨continuous_mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn hδn hsub a,
      mixedBoundaryArc_join ℓ (klein o) hcenter P q δ hqn hδn hsub a⟩
  · exact mixed_cut_center_mem_interior ℓ (klein o) hcenter P q δ havoid _ hcutMixed o rfl

end WP.Geometry.HyperbolicModel.FiniteCut
