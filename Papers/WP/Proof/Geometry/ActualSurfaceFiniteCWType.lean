import Papers.WP.Proof.Geometry.ActualCoreAbsoluteCW

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)

/-- ONE actual joint retained-arc configuration supplies every graph, Jordan disk,
absolute CW and original-surface deformation. There is no matching of independent depths. -/
theorem exists_actual_surface_finite_CW_type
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
      (_hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
      (_hform : ∀ i, HyperbolicMargulis.inFrame (P i) (γ i) =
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
      Nonempty (ContinuousMap.HomotopyEquiv (OrbitSurface Γ) (deepParabolicTruncation Γ δ)) := by
  obtain ⟨γ, P, q, δ, hδ, hq, hpole, hδB, hδe, hγ, hcut, hhigh, havoid, hdisj, _, _⟩ :=
    exists_actual_retained_side_arcs Γ o F hD hf ho depthBound hBound
  have hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hγ i).1).1
  have hform (i) := (hγ i).2
  refine ⟨γ, P, q, δ, hq, hδ, hpole, hhigh, havoid, hdisj, hcut, hprim, hform, hδe,
    hδB, ?_, ?_⟩
  · exact exists_actualCoreAbsoluteCW_at_configuration Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hδe
  · exact ⟨actualCoreHomotopyEquivAtDepth Γ hf δ hδ (lt_trans hδe (by norm_num))⟩

end WP.Geometry.HyperbolicDirichlet
