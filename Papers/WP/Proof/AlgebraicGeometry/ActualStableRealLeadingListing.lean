import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSlotPerm

/-! Order each component by its prescribed new lengths followed by its labelled old lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

open WP.V5.GenuineChildCut WP.V5.Local.Statements
variable {S : Fixed} {i : Fin S.n} {L : List ℝ} {D : MulticurveCutData S.n r}

namespace Star

variable (B : BoundaryList S i L) (P : Star S.g i D)
variable {v : Fin D.components}

def arrange (hv : v ≠ D.cuspVertex i)
    (a : List (Fin r)) (b : List (Other L)) (ha : a.Nodup) (hb : b.Nodup)
    (he : ∀ e, e ∈ a ↔ P.far e = v)
    (hj : ∀ j, j ∈ b ↔ D.cuspVertex (B.get j).val = v) : Listing B P v where
  away := hv
  slots := a.map Sum.inl ++ b.map Sum.inr
  distinct := by
    apply List.Nodup.append (ha.map Sum.inl_injective) (hb.map Sum.inr_injective)
    intro s hu hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,ht⟩ := List.mem_map.mp hw
    cases ht
  mem s := by
    rcases s with e|j <;> simp [target,he,hj]

theorem arrange_weights (hv : v ≠ D.cuspVertex i)
    (a : List (Fin r)) (b : List (Other L)) (ha : a.Nodup) (hb : b.Nodup)
    (he : ∀ e, e ∈ a ↔ P.far e = v)
    (hj : ∀ j, j ∈ b ↔ D.cuspVertex (B.get j).val = v)
    (x : PositiveLengths r) :
    (P.arrange B hv a b ha hb he hj).slots.map (weight B x) =
      a.map x.val ++ b.map fun j => S.L (B.get j).val := by
  rw [arrange,List.map_append,List.map_map,List.map_map]
  rfl

def Outer (D : MulticurveCutData S.n r) (i : Fin S.n) : Prop :=
  ∀ t, D.cuspVertex t = D.cuspVertex i ↔ t = i

def Paired (D : MulticurveCutData S.n r) (i : Fin S.n)
    (B : BoundaryList S i L) (j : Other L) : Prop :=
  ∀ t, D.cuspVertex t = D.cuspVertex i ↔ t = i ∨ t = (B.get j).val

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
