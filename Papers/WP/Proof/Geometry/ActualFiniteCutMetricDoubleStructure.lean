import Papers.WP.Proof.Geometry.MetricDoubleSwapComplete

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C

/-- The ACTUAL original Q metric is a closed subspace of the proper original Γ_U orbit.
No finite total area of that whole orbit is used. -/
instance finiteCutPoint_proper : ProperSpace (Space Γ C) :=
  ProperSpace.of_isClosed (imageDomain_closed Γ C
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z))

/-- Completeness is of the original glued metric, not an unidentified hyperbolic model. -/
instance finiteCutMetricDouble_complete (hB : (B).Nonempty) :
    CompleteSpace (finiteCutMetricDouble Δ F z hB) := by
  let : Nonempty B := hB.to_subtype
  exact WP.Geometry.MetricDouble.complete_of_complete B

/-- The whole canonical exchange of the two SAME original Q copies. -/
def finiteCutDoubleSwap (hB : (B).Nonempty) :
    finiteCutMetricDouble Δ F z hB ≃ᵢ finiteCutMetricDouble Δ F z hB := by
  letI : Nonempty B := hB.to_subtype
  exact WP.Geometry.MetricDouble.swap B

variable [IsCancelSMul Δ ℍ] (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (hz : z ∈ cutOpen Δ F)
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz

/-- The complete structure on the unchanged normal finite-cut Q/B/L/R, with all original
representative projection triangles. No infimum minimizer or cross-seam H chart is assumed. -/
theorem actual_finiteCut_metric_double_structure (hB : (B).Nonempty) :
    let L := finiteCutDoubleLeft Δ F z hB
    let R := finiteCutDoubleRight Δ F z hB
    let S := finiteCutDoubleSwap Δ F z hB
    (∀ p q : (Q).Point, dist (L p) (R q) = ⨅ b : B, dist p b.val + dist q b.val) ∧
    (∀ p q : (Q).Point, L p = R q ↔ p = q ∧ p ∈ B) ∧
    range L ∪ range R = univ ∧
    range L ∩ range R = L '' B ∧ L '' B = R '' B ∧
    Function.Involutive S ∧
    (∀ p : (Q).Point, S (L p) = R p ∧ S (R p) = L p) ∧
    {w | S w = w} = L '' B ∧
    CompleteSpace (finiteCutMetricDouble Δ F z hB) ∧
    ∀ u ∈ C, ((Q).project u).val = OrbitSurface.projection Γ u ∧
      S (L ((Q).project u)) = R ((Q).project u) ∧
      S (R ((Q).project u)) = L ((Q).project u) := by
  let : Nonempty B := hB.to_subtype
  dsimp only
  have hclosed := finiteCut_physicalBoundary_closed Δ F z
  have hinter := WP.Geometry.MetricDouble.whole_intersection B hclosed
  have hsides := WP.Geometry.MetricDouble.swapMap_sides B
  refine ⟨WP.Geometry.MetricDouble.cross_distance B,
    WP.Geometry.MetricDouble.left_eq_right_iff B hclosed,
    WP.Geometry.MetricDouble.whole_cover B, hinter.1, hinter.2,
    WP.Geometry.MetricDouble.swapMap_involutive B, ?_,
    WP.Geometry.MetricDouble.swap_fixed_set B hclosed, inferInstance, ?_⟩
  · intro p
    exact ⟨hsides.1 p, hsides.2 p⟩
  · intro u hu
    exact ⟨finiteCutQuotientSurface_project_value Δ hf F hs hd z hz u hu,
      hsides.1 _, hsides.2 _⟩

end WP.Geometry.HyperbolicModel.FiniteCut
