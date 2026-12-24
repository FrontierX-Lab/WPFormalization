import Papers.WP.Proof.Geometry.ActualCoreFixedConfigurationAnalyticCompatibility

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology Manifold ContDiff
open Set Metric Topology Filter unitInterval
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)

/-- One original CW configuration and its original characteristic map/cells
also supply the fixed analytic atlas, actual boundary and actual cusp collars.
No second depth, matching premise, Euler number or analytic attaching map is asserted. -/
theorem exists_actual_surface_finite_analytic_CW_common_realization
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (depthBound : ℝ) (hBound : 0 < depthBound) :
    ∃ (γ : ActualIdealIndex Γ o F hD → Γ)
      (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
      (q : ActualIdealIndex Γ o F hD → ℝ) (δ : ℝ)
      (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
      (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
      (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
        actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
      (havoid : ∀ i : ActualIdealIndex Γ o F hD,
        Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
          (actualIdealForbidden Γ o F hD i))
      (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
        (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
      (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
        ⋃ i : ActualIdealIndex Γ o F hD,
          {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})
      (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
      (hform : ∀ i, HyperbolicMargulis.inFrame (P i) (γ i) =
        HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
        HyperbolicMargulis.inFrame (P i) (γ i) =
          -HyperbolicModel.Axial.AxisClassification.unipotent (q i))
      (_hδe : δ < 1 / 8),
      δ < depthBound ∧
      (∃ χ : (Fin 2 → ℝ) → deepParabolicTruncation Γ δ,
      ContinuousOn χ (closedBall 0 1) ∧
      BijOn χ (ball 0 1) (actualCoreBoundaryImage Γ o δ)ᶜ ∧
      MapsTo χ (sphere 0 1) (actualCoreBoundaryImage Γ o δ) ∧
      χ '' closedBall 0 1 = univ ∧
      ∃ c : CWComplex (univ : Set (deepParabolicTruncation Γ δ)),
        @RelCWComplex.Finite (deepParabolicTruncation Γ δ) _ univ ∅ (@CWComplex.instRelCWComplex _
          _ univ c) ∧
        Nat.card (c.cell 0) = Nat.card (Quotient (actualFiniteCornerCycleSetoid Γ o F hD hf)) +
          Fintype.card (ActualIdealIndex Γ o F hD) ∧
        Nat.card (c.cell 1) = actualUnorientedEdgeCount Γ hf o F hD +
          Fintype.card (ActualIdealIndex Γ o F hD) ∧
        Nat.card (c.cell 2) = 1 ∧
        (∀ n : ℕ, 3 ≤ n → IsEmpty (c.cell n)) ∧
        ∃ (v : ActualCoreZeroIndex Γ o F hD P q δ hq hδ hf ≃ c.cell 0)
          (e : ActualCoreEdgeIndex Γ o F hD hf ≃ c.cell 1) (k : c.cell 2),
          (∀ a, c.map 0 (v a) ![] =
            actualCoreVertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut a) ∧
          (∀ a (t : I), c.map 1 (e a) ![2 * (t : ℝ) - 1] =
            actualCoreNativeArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut a t) ∧
          ∀ x, c.map 2 k x = χ x) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (OrbitSurface Γ) (deepParabolicTruncation Γ δ)) ∧
      ∃ hsmall : δ < 1 / 4,
    letI := actualFiniteReorientedChartedSpace Γ hf o F hD γ P q hprim hq hform hpole
      δ hδ hsmall hcut
    (atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ)).Finite ∧
    IsManifold (𝓡∂ 2) ω (deepParabolicTruncation Γ δ) ∧
    IsManifold (𝓡∂ 2) 1 (deepParabolicTruncation Γ δ) ∧
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ω
      (Subtype.val : deepParabolicTruncation Γ δ → OrbitSurface Γ) ∧
    (∀ e ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
      ∀ f ∈ atlas (EuclideanHalfSpace 2) (deepParabolicTruncation Γ δ),
        let T := e.symm.trans f
        let S := (𝓡∂ 2).symm ⁻¹' T.source ∩ range (𝓡∂ 2)
        ContDiffOn ℝ ω ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S ∧
          ∀ z ∈ S, 0 < (fderivWithin ℝ ((𝓡∂ 2) ∘ T ∘ (𝓡∂ 2).symm) S z).det) ∧
    IsCompact (deepParabolicTruncation Γ δ) ∧
    ConnectedSpace (deepParabolicTruncation Γ δ) ∧
    (𝓡∂ 2).boundary (deepParabolicTruncation Γ δ) =
      Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ) ∧
    (𝓡∂ 2).interior (deepParabolicTruncation Γ δ) =
      Subtype.val ⁻¹' interior (deepParabolicTruncation Γ δ) ∧
    (𝓡∂ 2).boundary (deepParabolicTruncation Γ δ) ⊆ actualCoreBoundaryImage Γ o δ ∧
    Nonempty ((𝓡∂ 2).boundary (deepParabolicTruncation Γ δ) ≃ₜ
      frontier (deepParabolicTruncation Γ δ)) ∧
    Nonempty (ConnectedComponents ((𝓡∂ 2).boundary (deepParabolicTruncation Γ δ)) ≃
      ParabolicCuspClass Γ) ∧
    Finite (ParabolicCuspClass Γ) ∧
    Nonempty (ActualIdealNuQuotient Γ hf o F hD ≃ ParabolicCuspClass Γ) ∧
    ((⋃ c : ParabolicCuspClass Γ,
      range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c)) = (deepParabolicTruncation Γ δ)ᶜ) ∧
    Pairwise (fun c d : ParabolicCuspClass Γ => Disjoint
      (range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c))
      (range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut d))) ∧
    (∀ c : ParabolicCuspClass Γ,
      let i := actualJointCuspIndex Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c
      IsOpenEmbedding (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c) ∧
      range (actualJointCuspCylinder Γ hf o F hD γ P q hprim hq hform hpole
        δ hδ hsmall.le hcut c) = cuspClassRegionAt Γ δ c ∧
      IsOpenEmbedding (actualCoreInwardCuspCollar Γ (γ i) (hprim i) (P i) (q i)
        (hform i) (hq i) δ hδ hsmall) ∧
      (∀ x : AddCircle (q i),
        (actualCoreInwardCuspCollar Γ (γ i) (hprim i) (P i) (q i) (hform i) (hq i)
          δ hδ hsmall
          (x, ⟨0, le_rfl, actualInwardCuspWidth_pos (q i) (hq i) δ hδ hsmall⟩)).val =
            actualHorocycle Γ (γ i) (P i) (q i) (hform i) δ x)) := by
  obtain ⟨γ, P, q, δ, hq, hδ, hpole, hhigh, havoid, hdisj, hcut, hprim, hform, hδe,
    hδB, hCW, hH⟩ :=
    exists_actual_surface_finite_CW_type Γ hf o F hD ho depthBound hBound
  have hsmall : δ < 1 / 4 := lt_trans hδe (by norm_num)
  refine ⟨γ, P, q, δ, hq, hδ, hpole, hhigh, havoid, hdisj, hcut, hprim, hform, hδe,
    hδB, hCW, hH, hsmall, ?_⟩
  exact actualCoreFixedConfiguration_analyticCompatibility Γ hf o F hD γ P q hprim hq
    hform hpole δ hδ hsmall hcut

end WP.Geometry.HyperbolicDirichlet
