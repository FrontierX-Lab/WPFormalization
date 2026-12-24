import Papers.WP.Proof.Geometry.ActualRetainedEndpointTransport
import Papers.WP.Proof.Geometry.ActualTruncatedBoundaryIncidence

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Topology unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.RetainedSides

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

include hf hpole hhigh havoid hdisj hcut in
/-- The EXISTING named true start belongs to the SAME original retained subset. -/
theorem retainedSideStartPoint_mem (j : Fin (dirichletVertices Γ o F).card) :
    retainedSideStartPoint Γ o F hD P q δ hq hδ hf j ∈ actualRetainedSide Γ o F hD δ j := by
  rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j]
  exact ⟨⟨0, by norm_num⟩, retainedSideArc_zero Γ o F hD P q δ hq hδ hf j⟩

include hf hpole hhigh havoid hdisj hcut in
/-- The EXISTING named true finish belongs to the SAME original retained subset. -/
theorem retainedSideFinishPoint_mem (j : Fin (dirichletVertices Γ o F).card) :
    retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j ∈ actualRetainedSide Γ o F hD δ j := by
  rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j]
  exact ⟨⟨1, by norm_num⟩, retainedSideArc_one Γ o F hD P q δ hq hδ hf j⟩

include hf hpole hhigh havoid hdisj hcut in
/-- Merely restrict the existing actual point to its proved original retained set. -/
def retainedStartInSide (j : Fin (dirichletVertices Γ o F).card) :
    actualRetainedSide Γ o F hD δ j :=
  ⟨retainedSideStartPoint Γ o F hD P q δ hq hδ hf j,
    retainedSideStartPoint_mem Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j⟩

include hf hpole hhigh havoid hdisj hcut in
def retainedFinishInSide (j : Fin (dirichletVertices Γ o F).card) :
    actualRetainedSide Γ o F hD δ j :=
  ⟨retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j,
    retainedSideFinishPoint_mem Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j⟩

include hf hpole hhigh havoid hdisj hcut in
/-- The original named endpoints have the unique least/greatest true chord parameters,
from the accepted actual ordered segment equality, not from an endpoint assumption. -/
theorem retained_named_parameter_bounds (j : Fin (dirichletVertices Γ o F).card) :
    ∃ s t : ℝ, s < t ∧
      (actualRetainedSideParameter Γ hf o F hD δ j
        (retainedStartInSide Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j) : ℝ) = s ∧
      (actualRetainedSideParameter Γ hf o F hD δ j
        (retainedFinishInSide Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j) : ℝ) = t ∧
      ∀ z : actualRetainedSide Γ o F hD δ j,
        s ≤ (actualRetainedSideParameter Γ hf o F hD δ j z : ℝ) ∧
          (actualRetainedSideParameter Γ hf o F hD δ j z : ℝ) ≤ t := by
  let a := orderedDirichletVertex Γ o F hD j
  let b := orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card j)
  have hab : a ≠ b := orderedDirichletVertex_adjacent_ne Γ hf o F hD j
  obtain ⟨s, t, _, hst, _, hs, ht⟩ :=
    retainedSideEndpoints_ordered Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j
  refine ⟨s, t, hst, ?_, ?_, ?_⟩
  · apply AffineMap.lineMap_injective ℝ hab
    rw [lineMap_actualRetainedSideParameter]
    exact (klein_retainedSideStartPoint Γ o F hD P q δ hq hδ hf j).trans hs
  · apply AffineMap.lineMap_injective ℝ hab
    rw [lineMap_actualRetainedSideParameter]
    exact (klein_retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j).trans ht
  · intro z
    have hm : klein z.val ∈ segment ℝ
        (retainedSideStart Γ o F hD P q δ hq hδ j)
        (retainedSideFinish Γ o F hD P q δ hq hδ j) := by
      rw [← klein_actualRetainedSide_eq_segment Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut j]
      exact ⟨z.val, z.property, rfl⟩
    rw [hs, ht, ← lineMap_actualRetainedSideParameter Γ hf o F hD δ j z] at hm
    exact (lineMap_mem_subsegment_iff a b hab s t _ hst.le).mp hm

include hf hpole hhigh havoid hdisj hcut in
/-- Actual named start is the genuine least point, and named finish the greatest. -/
theorem retained_named_endpoints_extremal (j : Fin (dirichletVertices Γ o F).card) :
    IsMinOn (actualRetainedSideParameter Γ hf o F hD δ j) univ
      (retainedStartInSide Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j) ∧
    IsMaxOn (actualRetainedSideParameter Γ hf o F hD δ j) univ
      (retainedFinishInSide Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j) := by
  obtain ⟨s, t, _, hs, ht, hb⟩ :=
    retained_named_parameter_bounds Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut j
  constructor
  · intro z _
    change (_ : ℝ) ≤ (_ : ℝ)
    rw [hs]
    exact (hb z).1
  · intro z _
    change (_ : ℝ) ≤ (_ : ℝ)
    rw [ht]
    exact (hb z).2

include hf hpole hhigh havoid hdisj hcut in
/-- LITERAL original upper-half-plane named endpoints pair in reverse at the SAME δ,
including every finite/ideal endpoint case and the original closing side. -/
theorem actual_retained_named_endpoints_reverse (j : Fin (dirichletVertices Γ o F).card) :
    (actualEdgeLabel Γ hf o F hD j)⁻¹ • retainedSideStartPoint Γ o F hD P q δ hq hδ hf j =
      retainedSideFinishPoint Γ o F hD P q δ hq hδ hf (actualEdgePairing Γ hf o F hD j) ∧
    (actualEdgeLabel Γ hf o F hD j)⁻¹ • retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j =
      retainedSideStartPoint Γ o F hD P q δ hq hδ hf (actualEdgePairing Γ hf o F hD j) := by
  let k := actualEdgePairing Γ hf o F hD j
  let S := retainedStartInSide Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
  let T := retainedFinishInSide Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut
  have hj := retained_named_endpoints_extremal Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut j
  have hk := retained_named_endpoints_extremal Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut k
  constructor
  · have he := actualRetainedSide_max_unique Γ hf o F hD δ k
      (actualRetainedSidePairingHomeomorph Γ hf o F hD δ j (S j)) (T k)
      ((actualRetainedSidePairing_isMaxOn_iff Γ hf o F hD δ j (S j)).mpr hj.1) hk.2
    exact congrArg Subtype.val he
  · have he := actualRetainedSide_min_unique Γ hf o F hD δ k
      (actualRetainedSidePairingHomeomorph Γ hf o F hD δ j (T j)) (S k)
      ((actualRetainedSidePairing_isMinOn_iff Γ hf o F hD δ j (T j)).mpr hj.2) hk.1
    exact congrArg Subtype.val he

include hf hpole hhigh havoid hdisj hcut in
/-- LITERAL actual Klein named-endpoint formulas, with no unjustified comparison of
independently chosen cusp frames or heights. -/
theorem actual_retained_named_klein_reverse (j : Fin (dirichletVertices Γ o F).card) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (((actualEdgeLabel Γ hf o F hD j)⁻¹ : Γ) : SL(2, ℝ))
    kleinAction g (retainedSideStart Γ o F hD P q δ hq hδ j) =
      retainedSideFinish Γ o F hD P q δ hq hδ (actualEdgePairing Γ hf o F hD j) ∧
    kleinAction g (retainedSideFinish Γ o F hD P q δ hq hδ j) =
      retainedSideStart Γ o F hD P q δ hq hδ (actualEdgePairing Γ hf o F hD j) := by
  have hh := actual_retained_named_endpoints_reverse Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut j
  constructor
  · rw [← klein_retainedSideStartPoint Γ o F hD P q δ hq hδ hf j, kleinAction_klein]
    change klein ((actualEdgeLabel Γ hf o F hD j)⁻¹ •
      retainedSideStartPoint Γ o F hD P q δ hq hδ hf j) = _
    rw [hh.1, klein_retainedSideFinishPoint]
  · rw [← klein_retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j, kleinAction_klein]
    change klein ((actualEdgeLabel Γ hf o F hD j)⁻¹ •
      retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j) = _
    rw [hh.2, klein_retainedSideStartPoint]

end WP.Geometry.HyperbolicDirichlet
