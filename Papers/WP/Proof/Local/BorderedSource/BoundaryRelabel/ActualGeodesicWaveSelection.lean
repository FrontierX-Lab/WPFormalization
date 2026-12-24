import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCurveIntersectionDescent
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PeriodicFibers

/-! Exact period representatives order the actual crossings of two
original simple geodesics and select a genuine consecutive surgery arc. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.RootedGeodesics

variable {R : CofiniteSurfaceGroup}

private theorem simple_original_periodic_on_anchor
    (a : ActualSimpleOriginalCurve R.val) (v : ℝ) :
    Periodic (projection R.val ∘ a.val.axis) a.val.period ∧
    InjOn (projection R.val ∘ a.val.axis) (Ico v (v+a.val.period)) := by
  let f := projection R.val ∘ a.val.axis
  have hPer (u : ℝ) : f (u+a.val.period) = f u := by
    change projection R.val (a.val.axis (u+a.val.period)) = projection R.val (a.val.axis u)
    rw [←a.val.translates]
    exact projection_smul R.val a.val.deck _
  refine ⟨hPer,?_⟩
  intro x hx y hy hxy
  have hx' : x-v ∈ Icc 0 a.val.period := ⟨sub_nonneg.mpr hx.1,by linarith [hx.2]⟩
  have hy' : y-v ∈ Icc 0 a.val.period := ⟨sub_nonneg.mpr hy.1,by linarith [hy.2]⟩
  have he : f (v+(x-v)) = f (v+(y-v)) := by
    simpa only [add_comm v,sub_add_cancel] using hxy
  rcases periodic_shift_closed_fibers a.val.period_pos hPer a.property v _ _ hx' hy' he with
    h | h | h
  · linarith
  · linarith [h.2,hy.2]
  · linarith [h.1,hx.2]

/-- All actual crossing points admit unique representatives on any written
fundamental interval of the first original geodesic. -/
theorem exists_actual_geodesic_intersection_times
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (hNe : curveTrace a.val ≠ curveTrace b.val) (v : ℝ) :
    ∃ F : Finset ℝ,
      (∀ t, t ∈ F ↔ t ∈ Ico v (v+a.val.period) ∧
        projection R.val (a.val.axis t) ∈ curveTrace b.val) ∧
      F.card = actualCurveTraceIntersectionCount a b := by
  classical
  let f := projection R.val ∘ a.val.axis
  let Q := curveTrace a.val ∩ curveTrace b.val
  let S : Set ℝ := Ico v (v+a.val.period) ∩ f ⁻¹' curveTrace b.val
  obtain ⟨hPer,hInj⟩ := simple_original_periodic_on_anchor a v
  have hQ := actual_distinct_cuff_trace_intersection_finite l a.val b.val hNe
  have hMaps : MapsTo f S Q := fun t ht => ⟨mem_image_of_mem _ (mem_range_self t),ht.2⟩
  have hS : S.Finite := hQ.of_injOn hMaps (hInj.mono inter_subset_left)
  let F := hS.toFinset
  have hMem (t : ℝ) : t ∈ F ↔ t ∈ S := hS.mem_toFinset
  let fQ (x : (↑F : Type)) : Q := ⟨f x.val,hMaps ((hMem _).mp x.property)⟩
  have hfQ : Function.Bijective fQ := by
    refine ⟨?_,?_⟩
    · intro x y h
      apply Subtype.ext
      exact hInj ((hMem _).mp x.property).1 ((hMem _).mp y.property).1 (congrArg Subtype.val h)
    · intro x
      obtain ⟨_,⟨t,rfl⟩,ht⟩ := x.property.1
      let u := toIcoMod a.val.period_pos v t
      have hU : u ∈ Ico v (v+a.val.period) := toIcoMod_mem_Ico a.val.period_pos v t
      have hEq : f u = x.val := (hPer.sub_zsmul_eq (toIcoDiv a.val.period_pos v t)).trans ht
      have hB : f u ∈ curveTrace b.val := by rw [hEq]; exact x.property.2
      exact ⟨⟨u,(hMem _).mpr ⟨hU,hB⟩⟩,Subtype.ext hEq⟩
  refine ⟨F,hMem,?_⟩
  have hCard := Nat.card_congr (Equiv.ofBijective fQ hfQ)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at hCard
  simpa only [actualCurveTraceIntersectionCount,hNe,ite_false,Q] using hCard

/-- If the original geodesics meet more than once, from any prescribed
crossing there is a first subsequent crossing before the next full period. -/
theorem exists_actual_next_geodesic_crossing_arc
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (hTwo : 2 ≤ actualCurveTraceIntersectionCount a b)
    (s : ℝ) (hs : projection R.val (a.val.axis s) ∈ curveTrace b.val) :
    ∃ t : ℝ, s < t ∧ t < s+a.val.period ∧
      projection R.val (a.val.axis t) ∈ curveTrace b.val ∧
      Disjoint ((projection R.val ∘ a.val.axis) '' Ioo s t) (curveTrace b.val) ∧
      InjOn (projection R.val ∘ a.val.axis) (Icc s t) := by
  classical
  have hNe : curveTrace a.val ≠ curveTrace b.val := by
    intro he
    simp [actualCurveTraceIntersectionCount,he] at hTwo
  obtain ⟨F,hF,hCard⟩ := exists_actual_geodesic_intersection_times l a b hNe s
  have hsF : s ∈ F := (hF s).mpr ⟨⟨le_rfl,lt_add_of_pos_right _ a.val.period_pos⟩,hs⟩
  let G := F.erase s
  have hGNonempty : G.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (F.erase s).card
    rw [Finset.card_erase_of_mem hsF]
    omega
  let t := G.min' hGNonempty
  have htG : t ∈ G := G.min'_mem hGNonempty
  have ht := (Finset.mem_erase.mp htG).2
  have hst : s < t := lt_of_le_of_ne ((hF t).mp ht).1.1 (Finset.mem_erase.mp htG).1.symm
  have hShort := ((hF t).mp ht).1.2
  refine ⟨t,hst,hShort,((hF t).mp ht).2,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ hβ
    have huF : u ∈ F := (hF u).mpr ⟨⟨hu.1.le,hu.2.trans hShort⟩,hβ⟩
    have huG : u ∈ G := Finset.mem_erase.mpr ⟨hu.1.ne',huF⟩
    exact hu.2.not_ge (G.min'_le u huG)
  · apply (simple_original_periodic_on_anchor a s).2.mono
    intro u hu
    exact ⟨hu.1,hu.2.trans_lt hShort⟩

/-- Two or more actual crossings determine a genuinely embedded segment
between consecutive crossings of the first geodesic with the second. -/
theorem exists_actual_embedded_consecutive_geodesic_crossing_arc
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (hTwo : 2 ≤ actualCurveTraceIntersectionCount a b) :
    ∃ s t : ℝ, s < t ∧ t < s+a.val.period ∧
      projection R.val (a.val.axis s) ∈ curveTrace b.val ∧
      projection R.val (a.val.axis t) ∈ curveTrace b.val ∧
      Disjoint ((projection R.val ∘ a.val.axis) '' Ioo s t) (curveTrace b.val) ∧
      InjOn (projection R.val ∘ a.val.axis) (Icc s t) := by
  classical
  have hNe : curveTrace a.val ≠ curveTrace b.val := by
    intro he
    simp [actualCurveTraceIntersectionCount,he] at hTwo
  obtain ⟨F,hF,hCard⟩ := exists_actual_geodesic_intersection_times l a b hNe 0
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
  have hStart := ((hF s).mp hs).2
  obtain ⟨t,hst,hShort,hEnd,hApart,hSimple⟩ :=
    exists_actual_next_geodesic_crossing_arc l a b hTwo s hStart
  exact ⟨s,t,hst,hShort,hStart,hEnd,hApart,hSimple⟩

/-- The two open subarcs determined by two actual crossing parameters split
all other intersection parameters. This gives the shorter-subarc bound. -/
theorem two_crossing_parameters_shorter_subarc (F : Finset ℝ) (s t L : ℝ)
    (hS : s ∈ F) (hT : t ∈ F) (hst : s < t)
    (hPeriod : ∀ x ∈ F, s ≤ x ∧ x < s + L) :
    2 * min (F.filter (fun x => s < x ∧ x < t)).card
      (F.filter (fun x => t < x ∧ x < s + L)).card + 2 ≤ F.card := by
  classical
  let U := F.filter (fun x => s < x ∧ x < t)
  let V := F.filter (fun x => t < x ∧ x < s + L)
  let B : Finset ℝ := {s,t}
  have hUV : Disjoint U V := Finset.disjoint_left.mpr (fun _ hu hv =>
    (Finset.mem_filter.mp hu).2.2.not_ge (Finset.mem_filter.mp hv).2.1.le)
  have hB : Disjoint B (U∪V) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    rcases (by simpa only [B,Finset.mem_insert,Finset.mem_singleton] using hx : x = s ∨ x = t) with
      hEq | hEq
    · subst x
      rcases Finset.mem_union.mp h with h | h
      · exact (lt_irrefl s) (Finset.mem_filter.mp h).2.1
      · exact hst.not_ge (Finset.mem_filter.mp h).2.1.le
    · subst x
      rcases Finset.mem_union.mp h with h | h
      · exact (lt_irrefl t) (Finset.mem_filter.mp h).2.2
      · exact (lt_irrefl t) (Finset.mem_filter.mp h).2.1
  have hEq : F = B ∪ (U∪V) := by
    ext x
    constructor
    · intro hx
      rcases lt_or_eq_of_le (hPeriod x hx).1 with hx₀ | rfl
      · rcases lt_trichotomy x t with hx₁ | rfl | hx₂
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx,hx₀,hx₁⟩))
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hx,hx₂,(hPeriod x hx).2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · have hPair : x = s ∨ x = t := by
          simpa only [B,Finset.mem_insert,Finset.mem_singleton] using h
        rcases hPair with rfl | rfl
        · exact hS
        · exact hT
      · exact (Finset.mem_union.mp h).elim
          (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
  have hCounts : F.card = 2+U.card+V.card := by
    simp only [hEq,Finset.card_union_of_disjoint hB,Finset.card_union_of_disjoint hUV,B,
      Finset.card_pair hst.ne,add_assoc]
  change 2 * min U.card V.card + 2 ≤ F.card
  have h₀ := min_le_left U.card V.card
  have h₁ := min_le_right U.card V.card
  omega

end WP.V5.BoundaryRelabelProposal
