import Papers.WP.Proof.Local.MarkedPhysicalClock

/-! Compare both physical times at one ordinary port to the sampled spatial labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def boundaryControl (N : ℕ) (r v : ℝ) (t : FiniteTree) : Prop :=
  ∀ (u : OrdinaryExplorationTree), u.val.val = t → ∀ p ∈ actualOrdinaryPreorderPortPaths u,
    ∀ x : I, (|actualOrdinaryPhysicalEntryTime t p.flatten - (x : ℝ)| ≤ r ∨
      |actualOrdinaryPhysicalExitTime t p.flatten - (x : ℝ)| ≤ r) →
        |physicalValue N t p.flatten - rankSample N t x| ≤ v

theorem physical_boundary {N : ℕ} {r v : ℝ} {t : FiniteTree} (hv : 0 ≤ v)
    (hn : 0 < N) (hr : 1 / (N : ℝ) ≤ r / 4)
    (hw : N ≤ (ordinaryMarkedWordReadout t).length)
    (hc : t ∉ entryFailure (r / 4) ∪ exitFailure (r / 4)) (hm : minimumControl N (v / 2) t)
    (hs : ∀ (i : ℕ) (x : I), i < (ordinaryMarkedWordReadout t).length →
      dist (rankTime (ordinaryMarkedWordReadout t) i) x ≤ r →
        |rankValue N t i - rankSample N t x| ≤ v / 2) :
    boundaryControl N (r / 4) v t := by
  rintro u rfl p hp x he
  obtain ⟨i,hi,hp⟩ := List.mem_iff_getElem.mp hp
  have hq := List.getElem?_eq_getElem hi
  rw [hp] at hq
  rw [physicalValue_eq N u hq]
  have h₀ := port_rank_lt u hq
  rcases he with he|he
  · have ha : |actualOrdinaryPhysicalEntryTime u.val.val p.flatten -
        (i : ℝ) / (ordinaryMarkedWordReadout u.val.val).length| < r / 4 :=
      lt_of_not_ge (fun hb => hc (Or.inl ⟨u,rfl,i,h₀,p,hq,hb⟩))
    refine (hs _ _ h₀ ?_).trans (half_le_self hv)
    rw [Subtype.dist_eq,Real.dist_eq,rankTime_val _ _ h₀.le]
    rw [abs_sub_comm] at ha
    refine (abs_sub_le _ _ _).trans ((add_le_add ha.le he).trans ?_)
    linarith [show 0 ≤ 1 / (N : ℝ) by positivity]
  obtain ⟨z,b,c,ht,hb,hwrd⟩ := actualOrdinaryPreorderPortPaths_subtree_marked_block u i p hq
  obtain ⟨j,hj,hlt,hd⟩ := hm.exitLabel z hwrd
  have ha : |actualOrdinaryPhysicalExitTime u.val.val p.flatten -
      ((i + (ordinaryMarkedWordReadout z.val.val).length : ℕ) : ℝ) /
        (ordinaryMarkedWordReadout u.val.val).length| < r / 4 :=
    lt_of_not_ge (fun h => hc (Or.inr ⟨u,z,i,p,b,c,rfl,hq,ht,hb,hwrd,h⟩))
  rw [hb] at hj hd
  rw [← hj,abs_sub_comm] at ha
  refine (abs_sub_le _ _ _).trans ((add_le_add hd (hs j x hlt ?_)).trans (add_halves _).le)
  rw [Subtype.dist_eq,Real.dist_eq]
  have h₁ := (rankTime_of_succ hw hn hlt).trans hr
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ ((abs_sub_le _ _ _).trans
    (add_le_add ha.le he))).trans ?_)
  linarith [show 0 ≤ 1 / (N : ℝ) by positivity]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
