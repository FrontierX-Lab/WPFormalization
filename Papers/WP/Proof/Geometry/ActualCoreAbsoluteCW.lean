import Papers.WP.Proof.Geometry.SingleTwoCellFiniteCW
import Papers.WP.Proof.Geometry.ActualCoreBoundaryOneSkeleton
import Papers.WP.Proof.Geometry.ActualCoreDiskCharacteristic

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.RetainedSides
open WP.Topology.SingleTwoCell

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ) (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
  ⋃ i : ActualIdealIndex Γ o F hD,
    {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})

variable (γ : ActualIdealIndex Γ o F hD → Γ)
variable (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
variable (hform : ∀ i, HyperbolicMargulis.inFrame (P i) (γ i) =
  HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
  HyperbolicMargulis.inFrame (P i) (γ i) =
    -HyperbolicModel.Axial.AxisClassification.unipotent (q i))
variable (hδe : δ < 1 / 8)

include γ hprim hform hδe in
/-- Pointwise common realization on ONE original frame/depth configuration.
The same original boundary maps and one actual Jordan disk fill produce the absolute CW. -/
theorem exists_actualCoreAbsoluteCW_at_configuration :
    ∃ χ : (Fin 2 → ℝ) → deepParabolicTruncation Γ δ,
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
          ∀ x, c.map 2 k x = χ x := by
  have hJ := actualTruncatedKleinFrontier_isJordanCurve Γ o F hD P q δ hq hδ hf hpole hhigh havoid
    hdisj hcut γ hprim hform hδe
  have hfill := actualTruncatedCell_eq_jordan_closed_fill Γ o F hD P q δ hq hδ hf hpole hhigh
    havoid hdisj hcut γ hprim hform hδe
  have hoc := center_mem_interior_actualTruncatedCell Γ o F hD P q δ havoid hcut
  have hJ' : Schoenflies.IsJordanCurve
      (frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ)) := by
    simpa only [actualCorePlaneChart, image_comp] using hJ
  have hfill' : actualCorePlaneChart '' actualTruncatedCell Γ o δ =
      frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ) ∪
        Schoenflies.inside (frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ)) := by
    simpa only [actualCorePlaneChart, image_comp] using hfill
  obtain ⟨χ, hc, hb, hs, hcover⟩ :=
    exists_actualCoreCharacteristic_of_jordan Γ o δ hf hδ hoc hJ' hfill'
  let b := actualCoreBoundaryCW Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim hform
    hδe
  have hfB := actualCoreBoundaryCW_finite Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ
    hprim hform hδe
  have hfinite (n : ℕ) : Finite (b.cell n) := by
    let : CWComplex (actualCoreBoundaryImage Γ o δ) := b
    let : RelCWComplex.Finite (actualCoreBoundaryImage Γ o δ) := hfB
    exact RelCWComplex.FiniteType.finite_cell n
  have hdim (n : ℕ) (hn : 2 ≤ n) : IsEmpty (b.cell n) :=
    actualCoreBoundaryCW_no_higher Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ hprim
      hform hδe n hn
  let c := extendOneTwoCell (actualCoreBoundaryImage Γ o δ) b hfinite hdim χ hc hb hs hcover
  have hcard := actualCoreBoundaryCW_card Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ
    hprim hform hδe
  refine ⟨χ, hc, hb, hs, hcover, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact extendOneTwoCell_finite _ _ _ _ _ _ _ _ _
  · calc
      Nat.card (c.cell 0) = Nat.card (b.cell 0) := by
        simpa using extendOneTwoCell_card _ b hfinite hdim χ hc hb hs hcover 0
      _ = _ := hcard.1
  · calc
      Nat.card (c.cell 1) = Nat.card (b.cell 1) := by
        simpa using extendOneTwoCell_card _ b hfinite hdim χ hc hb hs hcover 1
      _ = _ := hcard.2
  · have : IsEmpty (b.cell 2) := hdim 2 le_rfl
    simpa using extendOneTwoCell_card _ b hfinite hdim χ hc hb hs hcover 2
  · exact extendOneTwoCell_no_higher _ _ _ _ _ _ _ _ _
  · refine ⟨extendOneTwoCell_lowEquiv _ b hfinite hdim χ hc hb hs hcover 0 (by decide),
      extendOneTwoCell_lowEquiv _ b hfinite hdim χ hc hb hs hcover 1 (by decide),
      Sum.inr ⟨⟨rfl⟩⟩, ?_, ?_, ?_⟩
    · intro a
      exact actualCoreBoundaryCW_vertex Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ
        hprim hform hδe a
    · intro a t
      exact actualCoreBoundaryCW_native Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut γ
        hprim hform hδe a t
    · intro x
      rfl

end WP.Geometry.HyperbolicDirichlet
