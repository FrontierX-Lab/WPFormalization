import Papers.WP.Proof.Geometry.ActualCoreDiskCharacteristic
import Papers.WP.Proof.Geometry.CompactRelativeTwoCell

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Topology.PlanarJordanBridge
open WP.Topology.RelativeTwoCell

namespace WP.Geometry.HyperbolicDirichlet

/-- Same original group, center and finite Dirichlet data: arbitrarily small depths
carry ONE genuine relative 2-cell over the image of the ENTIRE lifted frontier.
The base includes geodesic seams. No CW structure on that base or Euler/genus claim
is asserted, and no characteristic-map/quotient/fill hypothesis is supplied. -/
theorem exists_actual_core_relative_two_cell
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (depthBound : ℝ) (hBound : 0 < depthBound) :
    ∃ δ : ℝ, 0 < δ ∧ δ < depthBound ∧ δ < 1 / 8 ∧
      IsCompact (actualCoreBoundaryImage Γ o δ) ∧
      IsClosed (actualCoreBoundaryImage Γ o δ) ∧
      ∃ χ : (Fin 2 → ℝ) → deepParabolicTruncation Γ δ,
        ContinuousOn χ (closedBall 0 1) ∧
        BijOn χ (ball 0 1) (actualCoreBoundaryImage Γ o δ)ᶜ ∧
        MapsTo χ (sphere 0 1) (actualCoreBoundaryImage Γ o δ) ∧
        χ '' closedBall 0 1 = univ ∧
        ∃ c : RelCWComplex (univ : Set (deepParabolicTruncation Γ δ))
          (actualCoreBoundaryImage Γ o δ),
          @RelCWComplex.Finite (deepParabolicTruncation Γ δ) _ univ
            (actualCoreBoundaryImage Γ o δ) c ∧
          Nat.card (c.cell 2) = 1 ∧
          (∀ n : ℕ, n ≠ 2 → IsEmpty (c.cell n)) ∧
          ∃ k : c.cell 2, ∀ x : Fin 2 → ℝ, c.map 2 k x = χ x := by
  obtain ⟨δ, hδ, hδB, hδe, _hcompact, hoc, _hcircle, _hkc, hJ, hfill⟩ :=
    exists_actual_truncated_jordan_fill Γ o F hD hf ho depthBound hBound
  have hJ' : Schoenflies.IsJordanCurve
      (frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ)) := by
    simpa only [actualCorePlaneChart, image_comp] using hJ
  have hfill' : actualCorePlaneChart '' actualTruncatedCell Γ o δ =
      frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ) ∪
        Schoenflies.inside
          (frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ)) := by
    simpa only [actualCorePlaneChart, image_comp] using hfill
  obtain ⟨χ, hχc, hχb, hχs, hχcover⟩ :=
    exists_actualCoreCharacteristic_of_jordan Γ o δ hf hδ hoc hJ' hfill'
  have hB := isClosed_actualCoreBoundaryImage Γ o δ hf hδ
  have hcover : actualCoreBoundaryImage Γ o δ ∪ χ '' closedBall 0 1 = univ := by
    rw [hχcover, union_univ]
  let c := compactDiskRelativeCW (actualCoreBoundaryImage Γ o δ) χ hχc hχb hχs hB hcover
  refine ⟨δ, hδ, hδB, hδe, isCompact_actualCoreBoundaryImage Γ o δ hf hδ,
    hB, χ, hχc, hχb, hχs, hχcover, c, ?_, ?_, ?_, ?_⟩
  · exact compactDiskRelativeCW_finite _ _ _ _ _ _ _
  · change Nat.card (ULift (PLift ((2 : ℕ) = 2))) = 1
    simp
  · intro n hn
    change IsEmpty (ULift (PLift (n = 2)))
    exact ⟨fun k => hn k.down.down⟩
  · exact ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩

end WP.Geometry.HyperbolicDirichlet
