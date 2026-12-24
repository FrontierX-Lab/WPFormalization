import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPartialCutPantsInduction

/-! Compatible original curves belong to definite components of the
complement. Any other component carrying an unretained cuff supplies
an intervening disjoint edge in the original curve graph. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} (A : Finset (Set (OrbitSurface R.val)))

private def apartRegion : Set (OrbitSurface R.val) :=
  (⋃ c ∈ A, c)ᶜ

private def apartCurveBase (a : ActualSimpleCurveApartFrom A) : OrbitSurface R.val :=
  projection R.val (a.val.val.axis 0)

private theorem apartCurve_trace_in_component (a : ActualSimpleCurveApartFrom A) :
    curveTrace a.val.val ⊆ connectedComponentIn (apartRegion A) (apartCurveBase A a) := by
  have hPre : IsPreconnected (curveTrace a.val.val) := by
    rw [curveTrace, ← range_comp]
    exact isPreconnected_range ((continuous_projection R.val).comp a.val.val.isometry.continuous)
  apply hPre.subset_connectedComponentIn (mem_image_of_mem _ (mem_range_self 0))
  intro p hp hCut
  obtain ⟨c,hc⟩ := mem_iUnion.mp hCut
  obtain ⟨hcA,hpc⟩ := mem_iUnion.mp hc
  exact Set.disjoint_left.mp (a.property c hcA) hp hpc

private theorem apartCurve_disjoint_of_components_ne (a b : ActualSimpleCurveApartFrom A)
    (hNe : connectedComponentIn (apartRegion A) (apartCurveBase A a) ≠
      connectedComponentIn (apartRegion A) (apartCurveBase A b)) :
    Disjoint (curveTrace a.val.val) (curveTrace b.val.val) := by
  apply Set.disjoint_left.mpr
  intro p hp hpb
  exact hNe ((connectedComponentIn_eq (apartCurve_trace_in_component A a hp)).trans
    (connectedComponentIn_eq (apartCurve_trace_in_component A b hpb)).symm)

/-- Either the literal disjoint-curve graph already joins the two original
curves, or every original compatible curve lies in their common component. -/
theorem actual_partial_cut_curve_path_or_unique_active_component
    (a b : ActualSimpleCurveApartFrom A) :
    Relation.ReflTransGen (fun x y : ActualSimpleCurveApartFrom A =>
      ActualCurveTraceStep x.val y.val) a b ∨
    ∀ c : ActualSimpleCurveApartFrom A,
      connectedComponentIn ((⋃ F ∈ A, F)ᶜ : Set (OrbitSurface R.val))
          (projection R.val (c.val.val.axis 0)) =
        connectedComponentIn ((⋃ F ∈ A, F)ᶜ : Set (OrbitSurface R.val))
          (projection R.val (a.val.val.axis 0)) := by
  classical
  let K (c : ActualSimpleCurveApartFrom A) :=
    connectedComponentIn (apartRegion A) (apartCurveBase A c)
  let Rel (x y : ActualSimpleCurveApartFrom A) : Prop := ActualCurveTraceStep x.val y.val
  by_cases hab : K a = K b
  · by_cases hAll : ∀ c : ActualSimpleCurveApartFrom A, K c = K a
    · exact Or.inr hAll
    · push Not at hAll
      obtain ⟨c,hc⟩ := hAll
      have hac := apartCurve_disjoint_of_components_ne A a c hc.symm
      have hcb := apartCurve_disjoint_of_components_ne A c b (fun h => hc (h.trans hab.symm))
      have hAC : Rel a c := Or.inr hac
      have hCB : Rel c b := Or.inr hcb
      exact Or.inl ((Relation.ReflTransGen.single hAC).tail hCB)
  · have hAB : Rel a b := Or.inr (apartCurve_disjoint_of_components_ne A a b hab)
    exact Or.inl (Relation.ReflTransGen.single hAB)

/-- Intersecting original curves in a partial cut either have a common
original disjoint neighbor, or every compatible original curve stays in
that same component of the actual complement. -/
theorem actual_intersecting_partial_cut_curves_have_neighbor_or_unique_component
    (a b : ActualSimpleCurveApartFrom A)
    (hMeet : (curveTrace a.val.val ∩ curveTrace b.val.val).Nonempty) :
    (∃ c : ActualSimpleCurveApartFrom A,
      Disjoint (curveTrace a.val.val) (curveTrace c.val.val) ∧
      Disjoint (curveTrace c.val.val) (curveTrace b.val.val)) ∨
    ∀ c : ActualSimpleCurveApartFrom A,
      connectedComponentIn ((⋃ F ∈ A, F)ᶜ : Set (OrbitSurface R.val))
          (projection R.val (c.val.val.axis 0)) =
        connectedComponentIn ((⋃ F ∈ A, F)ᶜ : Set (OrbitSurface R.val))
          (projection R.val (a.val.val.axis 0)) := by
  classical
  let K (c : ActualSimpleCurveApartFrom A) :=
    connectedComponentIn (apartRegion A) (apartCurveBase A c)
  have hab : K a = K b := by
    by_contra h
    exact (Set.not_disjoint_iff_nonempty_inter.mpr hMeet)
      (apartCurve_disjoint_of_components_ne A a b h)
  by_cases hAll : ∀ c : ActualSimpleCurveApartFrom A, K c = K a
  · exact Or.inr hAll
  · push Not at hAll
    obtain ⟨c,hc⟩ := hAll
    exact Or.inl ⟨c,apartCurve_disjoint_of_components_ne A a c hc.symm,
      apartCurve_disjoint_of_components_ne A c b (fun h => hc (h.trans hab.symm))⟩

end WP.V5.BoundaryRelabelProposal
