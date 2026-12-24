import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRotationTransport

/-! The original ordered tree, all of its marks and its direction bit
are determined by the rooted map and the distinguished vertex. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.SignedPlaneTree

open FiniteLabelledContour DyckStep

variable {m : ℕ} (hm : 0 < m) (s t : SignedPlaneTree m)
  (g : RootedQuadRotation.Iso (s.rotation hm) (t.rotation hm))
  (h : g.vertexMap (s.distinguished hm) = t.distinguished hm)

local notation "A" => s.contour hm
local notation "B" => t.contour hm
local notation "X" => originalPlaneSpatialTree (Prod.fst s)
local notation "Y" => originalPlaneSpatialTree (Prod.fst t)
local notation "L" => originalPlaneSpatialContour (X) 0
local notation "K" => originalPlaneSpatialContour (Y) 0
local notation "G" => descendingIso hm s t g h

include h in
private theorem eq_dist (i : s.Rank) (j : t.Rank) (hij : i.val = j.val) :
    (A).contour.successorGraph.dist (some ((A).vertex i)) none =
      (B).contour.successorGraph.dist (some ((B).vertex j)) none := by
  have hd : contourIso hm s t g (i, false) = (j, false) :=
    congrArg Subtype.val ((G).numbered i j hij)
  have he := contourIso_dist hm s t g h (i, false)
  rw [hd] at he
  exact he

include h in
private theorem eq_source (i : s.Rank) (j : t.Rank) (hij : i.val = j.val) :
    ((L).get i).sourceLabel = ((K).get j).sourceLabel := by
  let a : s.Rank := ⟨0, (A).size_pos⟩
  let b : t.Rank := ⟨0, (B).size_pos⟩
  have hs := (A).label_sub_eq_dist_sub_original_point ((A).vertex i) ((A).vertex a)
  have ht := (B).label_sub_eq_dist_sub_original_point ((B).vertex j) ((B).vertex b)
  rw [eq_dist hm s t g h i j hij, eq_dist hm s t g h a b rfl, ← ht] at hs
  change ((L).get i).sourceLabel - ((L).get a).sourceLabel =
    ((K).get j).sourceLabel - ((K).get b).sourceLabel at hs
  rw [planeSpatialContour_first_sourceLabel_zero (X) (A).size_pos,
    planeSpatialContour_first_sourceLabel_zero (Y) (B).size_pos, sub_zero, sub_zero] at hs
  exact hs

include h in
private theorem eq_numeric (i : s.Rank) (j : t.Rank) (hij : i.val = j.val) :
    planeSpatialNumericVisit ((L).get i) = planeSpatialNumericVisit ((K).get j) := by
  have hop : (planeSpatialOpposite (X) 0 i).val = (planeSpatialOpposite (Y) 0 j).val :=
    (G).opposite_number (s.duration.trans t.duration.symm) i j hij
  have hstep : (planeSpatialUnlabelledVisit (X) 0 i).step =
      (planeSpatialUnlabelledVisit (Y) 0 j).step := by
    have hiff := (planeSpatialVisit_up_iff_earlier (X) 0 i).trans
      ((show i.val < (planeSpatialOpposite (X) 0 i).val ↔
          j.val < (planeSpatialOpposite (Y) 0 j).val by rw [hij, hop]).trans
        (planeSpatialVisit_up_iff_earlier (Y) 0 j).symm)
    have step_ext (u v : DyckStep) (h : u = U ↔ v = U) : u = v := by
      cases u <;> cases v <;> simp_all
    exact step_ext _ _ hiff
  refine Prod.ext hstep (Prod.ext (eq_source hm s t g h i j hij) ?_)
  change ((L).get i).targetLabel = ((K).get j).targetLabel
  rw [planeSpatialContour_targetLabel_eq_opposite_sourceLabel,
    planeSpatialContour_targetLabel_eq_opposite_sourceLabel]
  exact eq_source hm s t g h _ _ hop

include h in
/-- Equality of the two signed inputs follows from the existence of a
single rooted isomorphism that sends the extra vertex to the extra vertex. -/
theorem eq_of_pointed_iso : s = t := by
  refine Prod.ext ?_ (G).bit
  apply originalPlaneSpatialNumericContour_input_injective m
  change (L).map planeSpatialNumericVisit = (K).map planeSpatialNumericVisit
  apply List.ext_getElem
  · rw [List.length_map, List.length_map, s.duration, t.duration]
  · intro k hi hj
    rw [List.getElem_map, List.getElem_map]
    rw [List.length_map] at hi hj
    exact eq_numeric hm s t g h ⟨k, hi⟩ ⟨k, hj⟩ rfl

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.SignedPlaneTree
