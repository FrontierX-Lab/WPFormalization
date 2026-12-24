import Papers.WP.Proof.Topology.ActualMixedMatchingQuotient

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet.CoreMatching
open WP.Topology WP.Topology.CyclicArcCircle WP.Topology.FiniteActualArcs
open WP.Topology.ActualFiniteCWCounts WP.Topology.ActualMixedNormalization
open WP.Topology.PartialMatchingClassification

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

/-- The SAME original tuple constructs its normalized finite side quotient and a genuine
standard orientable boundary pair, preserving original pprime and every older CW map. -/
theorem exists_actual_relative_matching_pair (σ : ℝ) (hσ : 0 < σ) :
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
        klein '' frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) =
          frontier (klein '' relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ∧
        actualCorePlaneChart '' frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) =
          frontier (actualCorePlaneChart '' relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ∧
        Schoenflies.IsJordanCurve
          (frontier (actualCorePlaneChart '' relativeFiniteCutTruncatedDomain Δ F z hz hf δ)) ∧
        actualCorePlaneChart '' relativeFiniteCutTruncatedDomain Δ F z hz hf δ =
          frontier (actualCorePlaneChart '' relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ∪
          Schoenflies.inside
            (frontier (actualCorePlaneChart '' relativeFiniteCutTruncatedDomain Δ F z hz hf δ)) ∧
        ∃ p : closedBall (0 : ℂ) 1 ≃ₜ relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
          (∀ x : closedBall (0 : ℂ) 1, (p x).val ∈ frontier
            (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ↔ x.val ∈ sphere 0 1) ∧
          (∀ x : closedBall (0 : ℂ) 1, (p x).val ∈ interior
            (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ↔ x.val ∈ ball 0 1) ∧
          (∀ hδn : 0 < δ, ∀ hδen : δ ≤ finiteCutCoreDepth Δ F z hz,
            IsQuotientMap (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p) ∧
            Function.Surjective (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p) ∧
            (∀ x y : closedBall (0 : ℂ) 1,
              relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p x =
                relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p y ↔
                ∃ a : Γ, a • (p x).val = (p y).val) ∧
            (∀ x y : closedBall (0 : ℂ) 1, x.val ∈ ball 0 1 →
              relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p x =
                relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p y → x = y) ∧
            (∀ x : closedBall (0 : ℂ) 1, (p x).val ∈ frontier C →
              (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p x).val.val =
                OrbitSurface.projection Γ (p x).val) ∧
            ∀ c : ParabolicCuspClass Γ, ∀ u : AddCircle (cuspClassShift Γ c),
              ∃ x : closedBall (0 : ℂ) 1,
                (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ (p x)).val =
                  finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδn hδen c u ∧
                (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p x).val =
                  finiteCutDepthHorocycle Δ F z hz hf hs hd (finiteCutCoreDepth Δ F z hz)
                    (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u) ∧
        Finite (trueCyclicSeamLabels Γ o ℓ hcenter) ∧
        (∀ hqn : ∀ i, q i ≠ 0, ∀ hδn : 0 < δ,
          ∀ s : trueCyclicSeamLabels Γ o ℓ hcenter,
            ∃ j : Fin (affineVertices ℓ).card,
              closedRelativeDeckContact Γ o ℓ s.val.2⁻¹ = segment ℝ
                (orderedAffineVertex ℓ (klein o) hcenter j)
                (orderedAffineVertex ℓ (klein o) hcenter
                  (finRotate (affineVertices ℓ).card j)) ∧
              ∃ Ψ : unitInterval ≃ₜ unitInterval, ∀ t : unitInterval,
                s.val.2⁻¹ • mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub
                  s.val.1 t = mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub
                    j (Ψ t)) ∧
        ∃ hA : IsCompact (relativeFiniteCutTruncatedDomain Δ F z hz hf δ),
        ∃ hpF : ∀ x : closedBall (0 : ℂ) 1,
          (p x).val ∈ frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ↔
            x.val ∈ sphere 0 1,
        ∃ a0 : MixedBoundaryPiece ℓ (klein o) hcenter,
        ∃ hτ : (mixedBoundaryNext ℓ (klein o) hcenter).IsCycleOn univ,
        ∃ b : sphere (0 : ℂ) 1 ≃ₜ
          frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf δ),
        ∃ p' : closedBall (0 : ℂ) 1 ≃ₜ relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
          p' = prescribedActualDisk _ hA.isClosed p hpF b ∧
          (∀ w : sphere (0 : ℂ) 1,
            (p' ⟨w.val, sphere_subset_closedBall w.property⟩).val = (b w).val) ∧
          (∀ x : closedBall (0 : ℂ) 1,
            (p' x).val ∈ frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ↔
              x.val ∈ sphere 0 1) ∧
          (∀ x : closedBall (0 : ℂ) 1,
            (p' x).val ∈ interior (relativeFiniteCutTruncatedDomain Δ F z hz hf δ) ↔
              x.val ∈ ball 0 1) ∧
          (∀ hqn : ∀ i, q i ≠ 0, ∀ hδn : 0 < δ,
            ∀ j : Fin (Fintype.card (MixedBoundaryPiece ℓ (klein o) hcenter)),
              ∀ t : unitInterval,
                (p' (WP.Topology.StandardPolygonDisk.standardDiskArc
                  (Fintype.card (MixedBoundaryPiece ℓ (klein o) hcenter)) j t)).val =
                mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn hδn hsub
                  (WP.Topology.CyclicArcCircle.cycleEnumeration
                    (mixedBoundaryNext ℓ (klein o) hcenter) hτ a0 j) t) ∧
          (∀ hδn : 0 < δ, ∀ hδen : δ ≤ finiteCutCoreDepth Δ F z hz,
            IsQuotientMap (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p') ∧
            Function.Surjective (relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p') ∧
            (∀ x y : relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
              relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen x =
                relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen y ↔
                EqvGen (cutSideStep Γ o ℓ hcenter
                  (relativeFiniteCutTruncatedDomain Δ F z hz hf δ)) x y) ∧
            (∀ x y : closedBall (0 : ℂ) 1,
              relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p' x =
                relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδn hδen p' y ↔
                EqvGen (cutSideStep Γ o ℓ hcenter
                  (relativeFiniteCutTruncatedDomain Δ F z hz hf δ)) (p' x) (p' y)) ∧
            ∃ J : Quotient (EqvGen.setoid (cutSideStep Γ o ℓ hcenter
                  (frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf δ)))) ≃ₜ
                range (cutBoundaryMap _ hA.isClosed
                  (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen)),
              ∀ x : frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf δ),
                (J (Quotient.mk (EqvGen.setoid (cutSideStep Γ o ℓ hcenter
                  (frontier (relativeFiniteCutTruncatedDomain Δ F z hz hf δ)))) x)).val =
                  cutBoundaryMap _ hA.isClosed
                    (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen) x) ∧
        ∃ hm : ∀ s : trueCyclicSeamLabels Γ o ℓ hcenter,
          ∃ j : Fin (affineVertices ℓ).card,
            closedRelativeDeckContact Γ o ℓ s.val.2⁻¹ = segment ℝ
              (orderedAffineVertex ℓ (klein o) hcenter j)
              (orderedAffineVertex ℓ (klein o) hcenter (finRotate (affineVertices ℓ).card j)),
          Function.Involutive (trueSeamMate Γ o ℓ hcenter hm) ∧
          (∀ s : trueCyclicSeamLabels Γ o ℓ hcenter,
            trueSeamMate Γ o ℓ hcenter hm s ≠ s ∧
            (trueSeamMate Γ o ℓ hcenter hm s).val.2 = s.val.2⁻¹) ∧
          (∀ hqn : ∀ i, q i ≠ 0, ∀ hδn : 0 < δ,
            ∀ s : trueCyclicSeamLabels Γ o ℓ hcenter,
              ∃ Ψ : unitInterval ≃ₜ unitInterval,
                StrictAnti Ψ ∧ Ψ 0 = 1 ∧ Ψ 1 = 0 ∧ ∀ t : unitInterval,
                  s.val.2⁻¹ • mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub
                    s.val.1 t =
                  mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub
                    (trueSeamMate Γ o ℓ hcenter hm s).val.1 (Ψ t)) ∧
          (∀ hqn : ∀ i, q i ≠ 0, ∀ hδn : 0 < δ,
            ∀ i : Fin (affineVertices ℓ).card, (∃ t : T, label i = .inr t) →
              ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
                ∀ y : ℍ, y ∈ D →
                  OrbitSurface.projection Γ
                    (mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub i t) =
                    OrbitSurface.projection Γ y →
                    mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn hδn hsub i t = y) ∧
          (∀ i : MixedIdealIndex ℓ (klein o) hcenter, ∀ hq : q i ≠ 0,
            ∀ hδn : 0 < δ, ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
              ∀ y : ℍ, y ∈ D →
                OrbitSurface.projection Γ
                  (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
                    (actualHorocycleHeight_pos (q i) δ hq hδn)
                    (mixedIdealLeft ℓ (klein o) hcenter i (P i))
                    (mixedIdealRight ℓ (klein o) hcenter i (P i)) t) =
                    OrbitSurface.projection Γ y →
                framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
                  (actualHorocycleHeight_pos (q i) δ hq hδn)
                  (mixedIdealLeft ℓ (klein o) hcenter i (P i))
                  (mixedIdealRight ℓ (klein o) hcenter i (P i)) t = y) ∧
          ∃ hqn0 : ∀ i, q i ≠ 0, ∃ hδ0 : 0 < δ,
          ∃ hArcA : ∀ a : MixedBoundaryPiece ℓ (klein o) hcenter, ∀ t : unitInterval,
            mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn0 hδ0 hsub a t ∈
              relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
            (∀ hδen : δ ≤ finiteCutCoreDepth Δ F z hz,
              (mixedZeroValues _ (mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn0 hδ0 hsub)
                hArcA (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ0 hδen)).Finite ∧
              ∀ a : MixedBoundaryPiece ℓ (klein o) hcenter,
                relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ0 hδen
                  ⟨mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn0 hδ0 hsub a 1,
                    hArcA a 1⟩ ∈
                  mixedZeroValues _
                    (mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn0 hδ0 hsub) hArcA
                    (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ0 hδen)) ∧
            (∀ hδen : δ ≤ finiteCutCoreDepth Δ F z hz,
              let A := relativeFiniteCutTruncatedDomain Δ F z hz hf δ
              let q0 := relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ0 hδen
              let arc0 := mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn0 hδ0 hsub
              let Q0 := WP.Topology.FiniteActualArcs.projectArc A arc0 hArcA q0
              let B0 := range (cutBoundaryMap A hA.isClosed q0)
              (∀ x y : A, EqvGen (cutSideStep Γ o ℓ hcenter A) x y →
                x.val ∈ range (fun a => arc0 a 0) → y.val ∈ range (fun a => arc0 a 0)) ∧
              ∃ cB : CWComplex B0,
                (let _ : CWComplex B0 := cB; RelCWComplex.Finite B0) ∧
                (∀ n : ℕ, 2 ≤ n → IsEmpty (cB.cell n)) ∧
                ∃ (vB : range (fun a => Q0 a 0) ≃ cB.cell 0)
                  (eB : range (fun a => Q0 a '' Ioo (0 : unitInterval) 1) ≃ cB.cell 1),
                  (∀ x : range (fun a => Q0 a 0), cB.map 0 (vB x) ![] = x.val) ∧
                  (∀ j : range (fun a => Q0 a '' Ioo (0 : unitInterval) 1),
                    ∀ t : unitInterval, cB.map 1 (eB j) ![2 * (t : ℝ) - 1] =
                      Q0 j.property.choose t) ∧
                  ∃ χ : (Fin 2 → ℝ) → finiteCutCompactCore Δ F z hz,
                    ContinuousOn χ (closedBall 0 1) ∧ BijOn χ (ball 0 1) B0ᶜ ∧
                    MapsTo χ (sphere 0 1) B0 ∧ χ '' closedBall 0 1 = univ ∧
                    (∀ x : closedBall (0 : Fin 2 → ℝ) 1,
                      χ x.val = relativeDiskToOriginalCore Δ F z hz hf hs hd δ hδ0 hδen p'
                        (WP.Topology.StandardPolygonDisk.complexPiDiskHomeomorph.symm x)) ∧
                    ∃ c : CWComplex (univ : Set (finiteCutCompactCore Δ F z hz)),
                      (let _ : CWComplex (univ : Set (finiteCutCompactCore Δ F z hz)) := c;
                        RelCWComplex.Finite (univ : Set (finiteCutCompactCore Δ F z hz))) ∧
                      Nat.card (c.cell 2) = 1 ∧ (∀ n : ℕ, 3 ≤ n → IsEmpty (c.cell n)) ∧
                      ∃ (v : cB.cell 0 ≃ c.cell 0) (e : cB.cell 1 ≃ c.cell 1) (k : c.cell 2),
                        (∀ i x, c.map 0 (v i) x = cB.map 0 i x) ∧
                        (∀ i x, c.map 1 (e i) x = cB.map 1 i x) ∧
                        ((∀ n, Module.Finite ℚ
                          (RationalHomology.group (finiteCutCompactCore Δ F z hz) n)) ∧
                         (∀ n, CategoryTheory.Limits.IsZero
                           (RationalHomology.group (finiteCutCompactCore Δ F z hz) (n + 3))) ∧
                         (∀ n, Module.Finite ℚ (RationalHomology.group
                           (finiteCutQuotientSurface Δ hf F hs hd z hz).Point n)) ∧
                         (∀ n, CategoryTheory.Limits.IsZero (RationalHomology.group
                           (finiteCutQuotientSurface Δ hf F hs hd z hz).Point (n + 3))) ∧
                         RationalRelativeDisk.bettiEuler (finiteCutCompactCore Δ F z hz) =
                           (Nat.card (range (fun a => Q0 a 0)) : ℤ) -
                             Nat.card (range (fun a => Q0 a '' Ioo (0 : unitInterval) 1)) + 1 ∧
                         RationalRelativeDisk.bettiEuler
                           (finiteCutQuotientSurface Δ hf F hs hd z hz).Point =
                           (Nat.card (range (fun a => Q0 a 0)) : ℤ) -
                             Nat.card (range (fun a => Q0 a '' Ioo (0 : unitInterval) 1)) + 1) ∧
                        ∀ x, c.map 2 k x = χ x) ∧
        (∀ hδen : δ ≤ finiteCutCoreDepth Δ F z hz,
          let A := relativeFiniteCutTruncatedDomain Δ F z hz hf δ
          let q0 := relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ0 hδen
          let arc0 := mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn0 hδ0 hsub
          let Q0 := WP.Topology.FiniteActualArcs.projectArc A arc0 hArcA q0
          let en := cycleEnumeration (mixedBoundaryNext ℓ (klein o) hcenter) hτ a0
          let Bfree := (⋃ i : Fin (affineVertices ℓ).card,
            ⋃ (_h : ∃ t : T, label i = .inr t), range (Q0 (.inl i))) ∪
              ⋃ j : MixedIdealIndex ℓ (klein o) hcenter, range (Q0 (.inr j))
          ∃ M : FiniteSideMatching (Fintype.card (MixedBoundaryPiece ℓ (klein o) hcenter)),
            (∀ j, M.mate j = j ↔
              (∃ i, en j = .inl i ∧ ∃ t : T, label i = .inr t) ∨ ∃ k, en j = .inr k) ∧
            ∃ η : Fin (Fintype.card (MixedBoundaryPiece ℓ (klein o) hcenter)) →
                unitInterval ≃ₜ unitInterval,
              (∀ j, η j 0 = 0) ∧ (∀ j, η j 1 = 1) ∧
              (∀ j, M.mate j = j → η j = Homeomorph.refl unitInterval) ∧
              ∃ p'' : closedBall (0 : ℂ) 1 ≃ₜ A,
                (∃ aut : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
                  p'' = aut.trans p') ∧
                (∀ x : closedBall (0 : ℂ) 1,
                  (p'' x).val ∈ frontier A ↔ x.val ∈ sphere 0 1) ∧
                (∀ x : closedBall (0 : ℂ) 1,
                  (p'' x).val ∈ interior A ↔ x.val ∈ ball 0 1) ∧
                (∀ j t, (p'' (M.arc j t)).val = arc0 (en j) (η j t)) ∧
                (∀ x y : closedBall (0 : ℂ) 1, q0 (p'' x) = q0 (p'' y) ↔
                  EqvGen M.relation x y) ∧
                ∃ E : Quot M.relation ≃ₜ finiteCutCompactCore Δ F z hz,
                  (∀ x, E (Quot.mk M.relation x) = q0 (p'' x)) ∧
                  (∀ x, x ∈ WP.Geometry.HyperbolicDirichlet.CoreMatching.matchingFreeBoundary M ↔
                    E x ∈ Bfree) ∧
                  ∃ g b : ℕ, ∃ _U : WP.Topology.StandardOrientable.PairModel
                      (finiteCutCompactCore Δ F z hz) Bfree g b,
                    WP.Topology.StandardOrientable.HasPolygonGenus
                      (finiteCutCompactCore Δ F z hz) Bfree g ∧
                    Nat.card (ConnectedComponents Bfree) = b ∧
                    RationalRelativeDisk.bettiEuler
                      (finiteCutQuotientSurface Δ hf F hs hd z hz).Point =
                        (2 : ℤ) - 2 * (g : ℤ) - (b : ℤ) ∧
                    ∀ g' b' : ℕ, WP.Topology.StandardOrientable.PairModel
                      (finiteCutCompactCore Δ F z hz) Bfree g' b' → g' = g ∧ b' = b) ∧
        ∀ i : MixedIdealIndex ℓ (klein o) hcenter, ∀ hq : q i ≠ 0, ∀ hδ : 0 < δ,
          let A := framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
            (actualHorocycleHeight_pos (q i) δ hq hδ)
            (mixedIdealLeft ℓ (klein o) hcenter i (P i))
            (mixedIdealRight ℓ (klein o) hcenter i (P i))
          IsClosedEmbedding A ∧
            range A = D ∩ {x : ℍ | ((P i)⁻¹ • x).im = actualHorocycleHeight (q i) δ} ∧
            ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → A t ∈ interior D := by
  classical
  obtain ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, H, hH, htriangle, hfinite, hpair,
    γ, P, q, Y, hframe, hY, δ, hδp, hδσ, hδe, hδsmall, hhigh, hstrip, havoid,
    hdisj, hcut, hcore, hside, hboundary, hKfront, hPfront, hJordan, hfill,
    p, hpF, hpI, hpchar, hFiniteLabels, hMateRaw, hA, hpF0, a0, hτ, b,
    p', hp'def, hp'Sp, hp'F, hp'I, hp'Seg, hp'glue,
    hm, hInvMate, hNoFixed, hNorm, hPhys, hHoro, hqn0, hδ0, hArcA, hZero, hCWE, harcs⟩ :=
      exists_actual_relative_cellular_euler Δ F z hz hf hs hd σ hσ
  refine ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, H, hH, htriangle, hfinite, hpair,
    γ, P, q, Y, hframe, hY, δ, hδp, hδσ, hδe, hδsmall, hhigh, hstrip, havoid,
    hdisj, hcut, hcore, hside, hboundary, hKfront, hPfront, hJordan, hfill,
    p, hpF, hpI, hpchar, hFiniteLabels, hMateRaw, hA, hpF0, a0, hτ, b,
    p', hp'def, hp'Sp, hp'F, hp'I, hp'Seg, hp'glue,
    hm, hInvMate, hNoFixed, hNorm, hPhys, hHoro, hqn0, hδ0, hArcA, hZero, hCWE, ?_, harcs⟩
  intro hδen
  let A := relativeFiniteCutTruncatedDomain Δ F z hz hf δ
  let q0 := relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ0 hδen
  let arc0 := mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn0 hδ0 hsub
  let Q0 := WP.Topology.FiniteActualArcs.projectArc A arc0 hArcA q0
  let en := cycleEnumeration (mixedBoundaryNext ℓ (klein o) hcenter) hτ a0
  let phys (i : Fin (affineVertices ℓ).card) : Prop := ∃ t : T, label i = .inr t
  let Bfree := (⋃ i : Fin (affineVertices ℓ).card, ⋃ (_h : phys i), range (Q0 (.inl i))) ∪
    ⋃ j : MixedIdealIndex ℓ (klein o) hcenter, range (Q0 (.inr j))
  let arci (i : Fin (affineVertices ℓ).card) := arc0 (.inl i)
  have hAD : A ⊆ fundamentalDomain Γ C o := fun _ hx => hx.1
  obtain ⟨_, hcontjoin, hfib, hcover, _, _⟩ := hboundary hqn0 hδ0
  have hEmb (i) : Function.Injective (arci i) :=
    ((hside hqn0 hδ0).1 i).2.2.2.1.injective
  have hRange (i) : range (arc0 (.inl i)) = mixedRetainedSide ℓ (klein o) hcenter A i :=
    ((hside hqn0 hδ0).1 i).2.2.2.2.1
  have hArcD (i) (t : unitInterval) : arci i t ∈ fundamentalDomain Γ C o :=
    hAD (hArcA (.inl i) t)
  have hSF (i j) (s t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
      (he : arci i s = arci j t) : i = j :=
    Sum.inl.inj (cyclicFiber_open_right (mixedBoundaryNext ℓ (klein o) hcenter) ht0 ht1
      (hfib (.inl i, s) (.inl j, t) he)).1
  have hnorm (s : trueCyclicSeamLabels Γ o ℓ hcenter) :
      ∃ Ψ : unitInterval ≃ₜ unitInterval, StrictAnti Ψ ∧ Ψ 0 = 1 ∧ Ψ 1 = 0 ∧
        ∀ t, s.val.2⁻¹ • arci s.val.1 t =
          arci (trueSeamMate Γ o ℓ hcenter hm s).val.1 (Ψ t) := hNorm hqn0 hδ0 s
  have hPhys' (i) (hi : phys i) (t : unitInterval) (ht0 : 0 < (t : ℝ))
      (ht1 : (t : ℝ) < 1) (y : ℍ) (hy : y ∈ fundamentalDomain Γ C o)
      (he : OrbitSurface.projection Γ (arci i t) = OrbitSurface.projection Γ y) :
      arci i t = y := hPhys hqn0 hδ0 i hi t ht0 ht1 y hy he
  have hNS := trueSeam_not_physical Γ o ℓ hcenter hcompact hm arci C phys
    hArcD hSF hPhys' hnorm
  have hNP (i) (hi : ¬phys i) : ∃ s : trueCyclicSeamLabels Γ o ℓ hcenter, s.val.1 = i := by
    cases he : label i with
    | inl a =>
        exact trueSeam_exists_of_deck_label Γ o G hG ℓ hcenter hseam label
          (fun k => (hlabel k).2) i a he
    | inr t => exact (hi ⟨t, he⟩).elim
  obtain ⟨M, hMs, hFixed, hPair, η, hη0, hη1, hηfree, hηnorm⟩ :=
    exists_mixed_matching Γ o ℓ hcenter hcompact hm arci hEmb en phys hNP hNS hnorm
  let ηa (a : MixedBoundaryPiece ℓ (klein o) hcenter) := η (en.symm a)
  obtain ⟨p'', hAut, hpF'', hpI'', hSeg⟩ := exists_reparametrized_actual_disk A hA.isClosed
    p' hp'F (mixedBoundaryNext ℓ (klein o) hcenter) hτ a0 arc0
    (fun a => (hcontjoin a).1) (fun a => (hcontjoin a).2) hfib hcover ηa
    (fun a => hη0 (en.symm a)) (fun a => hη1 (en.symm a))
  have hp (j) (t : unitInterval) : (p'' (M.arc j t)).val = arc0 (en j) (η j t) := by
    have ht := hSeg j t
    change (p'' (WP.Topology.StandardPolygonDisk.standardDiskArc _ j t)).val =
      arc0 (en j) (η (en.symm (en j)) t) at ht
    rw [en.symm_apply_apply] at ht
    simpa only [WP.Topology.StandardPolygonDisk.standardDiskArc_eq_matchingArc M] using ht
  have hStep := mixed_matching_step_iff Γ o ℓ hcenter hcompact hm A arc0 hRange en M
    hMs hPair η hηnorm p'' hp
  have hChains := equiv_eqvGen_iff p''.toEquiv M.relation
    (cutSideStep Γ o ℓ hcenter A) hStep
  let r : C(closedBall (0 : ℂ) 1, finiteCutCompactCore Δ F z hz) :=
    ⟨fun x => q0 (p'' x), q0.continuous.comp p''.continuous⟩
  have hker (x y : closedBall (0 : ℂ) 1) : r x = r y ↔ EqvGen M.relation x y :=
    ((hp'glue hδ0 hδen).2.2.1 (p'' x) (p'' y)).trans (hChains x y).symm
  have hsurj : Function.Surjective r :=
    (relativeTruncatedToOriginalCore_surjective Δ F z hz hf hs hd δ hδ0 hδen).comp p''.surjective
  obtain ⟨E, hval, hB, g, b, ⟨U⟩⟩ := exists_matching_pair M (cycle_card_pos a0) r hsurj hker
  have hRarc (j) (t : unitInterval) : r (M.arc j t) = Q0 (en j) (η j t) :=
    congrArg q0 (Subtype.ext (hp j t))
  have hRfree (j) (hj : M.mate j = j) (t : unitInterval) :
      r (M.arc j t) = Q0 (en j) t := by
    rw [hRarc, hηfree j hj]
    rfl
  have hBF : (⋃ j, ⋃ (_h : M.mate j = j), range (fun t : unitInterval => r (M.arc j t))) =
      Bfree := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hj, t, ht⟩ := mem_iUnion.mp hx
      have he := (hRfree j hj t).symm.trans ht
      rcases (hFixed j).mp hj with ⟨i, hi, hph⟩ | ⟨c, hc⟩
      · exact Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hph, t, by simpa only [hi] using he⟩⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨c, t, by simpa only [hc] using he⟩)
    · intro hx
      rcases hx with hx | hx
      · obtain ⟨i, hx⟩ := mem_iUnion.mp hx
        obtain ⟨hi, t, ht⟩ := mem_iUnion.mp hx
        let j := en.symm (.inl i)
        have hj : M.mate j = j := (hFixed j).mpr (Or.inl ⟨i, en.apply_symm_apply _, hi⟩)
        refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, t, ?_⟩⟩
        exact (hRfree j hj t).trans ((congrArg (fun a => Q0 a t)
          (en.apply_symm_apply _)).trans ht)
      · obtain ⟨c, t, ht⟩ := mem_iUnion.mp hx
        let j := en.symm (.inr c)
        have hj : M.mate j = j := (hFixed j).mpr (Or.inr ⟨c, en.apply_symm_apply _⟩)
        refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, t, ?_⟩⟩
        exact (hRfree j hj t).trans ((congrArg (fun a => Q0 a t)
          (en.apply_symm_apply _)).trans ht)
  have U' : WP.Topology.StandardOrientable.PairModel (finiteCutCompactCore Δ F z hz)
      Bfree g b := hBF ▸ U
  have hImage := hB.trans hBF
  have hFree (x) : x ∈ WP.Geometry.HyperbolicDirichlet.CoreMatching.matchingFreeBoundary M ↔
      E x ∈ Bfree := by rw [← hImage, E.injective.mem_set_image]
  have heuler : RationalRelativeDisk.bettiEuler (finiteCutCompactCore Δ F z hz) =
      (2 : ℤ) - 2 * (g : ℤ) - (b : ℤ) := U'.singular_euler
  refine ⟨M, hFixed, η, hη0, hη1, hηfree, p'', hAut, hpF'', hpI'', hp, hker,
    E, hval, hFree, g, b, U', ⟨b, ⟨U'⟩⟩, U'.boundary_components_card,
    (finiteCut_quotient_bettiEuler_eq_core Δ F z hz hf hs hd).trans heuler, ?_⟩
  intro g' b' Ualt
  exact WP.Topology.StandardOrientable.parameters_unique Ualt U'

end WP.Geometry.HyperbolicModel.FiniteCut
