import Papers.WP.Proof.Local.MarkedSignedSample

/-! Measurability on the original finite tree space at every fixed time. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder
open CodeCoordinates

theorem measurable_signedValue (N : ℕ) (x : I) :
    Measurable (fun t : FiniteTree => signedValue N t x) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  by_cases hn : Nonempty (Coordinates s)
  · obtain ⟨y⟩ := hn
    let addr (t : FiniteTree) := ((finiteContourEdgeVisits t).get (signedIndex t x)).1
    have he (u : Coordinates s) : addr ⟨s,u⟩ = addr ⟨s,y⟩ := by
      let F (l : List (List Bool × Bool)) :=
        (l[originalSignedLabelVisitIndex l.length x]?.getD ([],false)).1
      have hF (t : FiniteTree) : F (finiteContourEdgeVisits t) = addr t := by
        change (((finiteContourEdgeVisits t)[(signedIndex t x).val]?).getD ([],false)).1 = _
        rw [List.getElem?_eq_getElem (signedIndex t x).isLt]
        rfl
      rw [← hF, ← hF,finiteContourEdgeVisits_ignore_angles s u y]
    have h : Measurable (fun u : Coordinates s =>
        signedScale N * ((trace (.inl ⟨s,u⟩) (addr ⟨s,y⟩)).map Prod.snd).getD 0) :=
      measurable_const.mul (((measurable_trace_label _).comp measurable_inl).comp
        (WP.V5.BC.measurable_sigma_inclusion s))
    convert h using 1
    funext u
    change signedValue N ⟨s,u⟩ x = _
    rw [signedValue,signedValue_label,← he u]
  have : IsEmpty (Coordinates s) := not_nonempty_iff.mp hn
  exact measurable_of_countable _

theorem measurable_signedPhase_value {J : Type} [Fintype J] (b : J → ℝ) (x : J → I) (N : ℕ) :
    Measurable fun t => signedPhase b x (signedValue N t) := by
  unfold signedPhase
  have hm (j : J) := measurable_signedValue N (x j)
  fun_prop

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
