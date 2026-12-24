import Papers.WP.Proof.Geometry.SaturatedTruncatedSideGluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet.CoreMatching
open WP.Topology.CyclicArcCircle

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

/-- ONE original tuple and delta, with the original disk corrected to the actual mixed
boundary word, genuine retained-matrix reparametrizations and finite generated gluing. -/
theorem exists_actual_relative_prescribed_gluing (σ : ℝ) (hσ : 0 < σ) :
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
    p, hpF, hpI, hpchar, harcs⟩ := exists_actual_relative_jordan_disk
      Δ F z hz hf hs hd σ hσ
  let A := relativeFiniteCutTruncatedDomain Δ F z hz hf δ
  have hA : IsCompact A := relativeFiniteCutTruncatedDomain_compact
    Δ F z hz hf hs hd δ hδp hδe.le
  have hAD : A ⊆ fundamentalDomain Γ C o := fun _ hx => hx.1
  have hsat : ∀ x ∈ fundamentalDomain Γ C o, ∀ y ∈ fundamentalDomain Γ C o,
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y → x ∈ A → y ∈ A := by
    intro x _ y hy he hx
    refine ⟨hy, ?_⟩
    change OrbitSurface.projection Γ y ∈ deepParabolicTruncation Γ δ
    rw [← he]
    exact hx.2
  have hqn (i : MixedIdealIndex ℓ (klein o) hcenter) : q i ≠ 0 := (hframe i).2.2.1
  obtain ⟨hτ, hcontjoin, hfib, hcover, _, _⟩ := hboundary hqn hδp
  let a0 : MixedBoundaryPiece ℓ (klein o) hcenter := .inl ⟨0, by omega⟩
  let arc := mixedBoundaryArc ℓ (klein o) hcenter P q δ hqn hδp hsub
  let e : AddCircle (1 : ℝ) ≃ₜ frontier A :=
    (circleArcHomeomorph (mixedBoundaryNext ℓ (klein o) hcenter) hτ a0 arc
      (fun a => (hcontjoin a).1) (fun a => (hcontjoin a).2) hfib).trans
        (Homeomorph.setCongr hcover)
  let b : sphere (0 : ℂ) 1 ≃ₜ frontier A :=
    (AddCircle.homeomorphCircle one_ne_zero).symm.trans e
  let p' := prescribedActualDisk A hA.isClosed p hpF b
  have hp'F := prescribedActualDisk_frontier A hA.isClosed p hpF b
  have hp'I := prescribedActualDisk_interior A hA.isClosed p hpF b
  have hoC : o ∈ interior C := component_subset_interior_domain Δ F z
    (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf)
  refine ⟨G, hG, ℓ, hcenter, hclosure, hseam, hphysical, hn, hcycle,
    label, hlabelInj, hlabel, hpoint, hsub, hcompact, H, hH, htriangle, hfinite, hpair,
    γ, P, q, Y, hframe, hY, δ, hδp, hδσ, hδe, hδsmall, hhigh, hstrip, havoid,
    hdisj, hcut, hcore, hside, hboundary, hKfront, hPfront, hJordan, hfill,
    p, hpF, hpI, hpchar, finite_trueCyclicSeamLabels Γ o ℓ hcenter hcompact, ?_,
    hA, hpF, a0, hτ, b, p', rfl,
    prescribedActualDisk_sphere A hA.isClosed p hpF b, hp'F, hp'I, ?_, ?_, harcs⟩
  · intro hqn' hδn s
    exact exists_retained_side_mate_reparam Γ o ℓ hcenter C A (pieceDomain_invariant Δ F z)
      hclosure hpoint hsub hcompact hAD hsat
      (mixedRetainedSideArc ℓ (klein o) hcenter P q δ hqn' hδn hsub)
      (fun i => ((hside hqn' hδn).1 i).2.2.2.1)
      (fun i => ((hside hqn' hδn).1 i).2.2.2.2.1) s
  · intro hqn' hδn j t
    rw [show (p' (WP.Topology.StandardPolygonDisk.standardDiskArc _ j t)).val =
      (b (AddCircle.homeomorphCircle one_ne_zero
        (WP.Topology.FiniteCyclicInterval.segmentMap _ (j, t)))).val from
          prescribedActualDisk_sphere A hA.isClosed p hpF b _]
    change (e ((AddCircle.homeomorphCircle one_ne_zero).symm
      ((AddCircle.homeomorphCircle one_ne_zero) _))).val = _
    rw [Homeomorph.symm_apply_apply]
    exact circleArcHomeomorph_segment_value (mixedBoundaryNext ℓ (klein o) hcenter)
      hτ a0 arc (fun a => (hcontjoin a).1) (fun a => (hcontjoin a).2) hfib j t
  · intro hδn hδen
    let q0 := relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδn hδen
    have hq0 (x y : A) : q0 x = q0 y ↔
        OrbitSurface.projection Γ x.val = OrbitSurface.projection Γ y.val :=
      (relativeTruncatedToOriginalCore_fiber Δ F z hz hf hs hd δ hδn hδen x y).trans
        (OrbitSurface.projection_eq_iff Γ x.val y.val).symm
    have hgen (x y : A) : q0 x = q0 y ↔ EqvGen (cutSideStep Γ o ℓ hcenter A) x y :=
      (hq0 x y).trans (projection_eq_iff_cutSideEqv Γ o ℓ hcenter C
        (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) hclosure hpoint hsub
        hcompact (pieceDomain_geodesicallyConvex Δ F z) hoC
        (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) A hAD hsat x y)
    exact ⟨relativeDiskToOriginalCore_quotient Δ F z hz hf hs hd δ hδn hδen p',
      relativeDiskToOriginalCore_surjective Δ F z hz hf hs hd δ hδn hδen p', hgen,
      (fun x y => hgen (p' x) (p' y)),
      exists_cut_boundary_graph_homeomorph Γ C o (pieceDomain_invariant Δ F z)
        (pieceDomain_closed Δ F z) ℓ hcenter hclosure hpoint hsub hcompact
        (pieceDomain_geodesicallyConvex Δ F z) hoC
        (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) A hA hAD hsat q0 hq0⟩

end WP.Geometry.HyperbolicModel.FiniteCut
