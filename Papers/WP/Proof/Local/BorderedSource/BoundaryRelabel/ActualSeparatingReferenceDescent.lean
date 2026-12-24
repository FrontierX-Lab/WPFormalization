import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualComplexityOneReferencePaths
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels

/-! The actual separating old-cuff path reduces the exact intersection
count while keeping the literal spectator reference axes. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "m" => pantsDimension g n
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
local notation "e" => WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l

/-- The actual coherent quotient carries each original native reference trace to its PSL trace. -/
theorem actual_native_reference_trace
    (D : ReferencePants R P g) (i : Fin m) :
    e '' Classes.trace Δ ((actualReferencePantsCut R l P D).classes i) = curveTrace (D.axis i) := by
  rw [(actualReferencePantsCut R l P D).class_eq i,Classes.trace_classOf,image_image]
  rfl

/-- The original target's spectator disjointness survives the same coherent group lift. -/
theorem actual_native_target_avoids_retained_reference
    (D : ReferencePants R P g) (i : Fin m) (b : ActualSimpleOriginalCurve R.val)
    (hb : ∀ j, j ≠ i → Disjoint (curveTrace b.val) (curveTrace (D.axis j))) :
    let C := actualReferencePantsCut R l P D
    let F := orderedCut Δ C.classes
    ∀ k ∈ F, k ≠ C.classes i → Disjoint (π '' range b.val.axis) (Classes.trace Δ k) := by
  classical
  intro C F k hk hki
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  have hD := hb j (fun hj => hki (congrArg C.classes hj))
  have hTrace : e '' (π '' range b.val.axis) = curveTrace b.val := by rw [image_image]; rfl
  exact Set.disjoint_left.mp hD (hTrace ▸ mem_image_of_mem e hx)
    (actual_native_reference_trace l D j ▸ mem_image_of_mem e hy)

/-- A genuine separating reference cuff and a target away from the
spectators cannot have exactly one original intersection. -/
theorem actual_separating_reference_cuff_cannot_hit_once
    (D : ReferencePants R P g) (i : Fin m) (hNonloop : OriginalNativeCuffNonloop l D i)
    (b : ActualSimpleOriginalCurve R.val)
    (hb : ∀ j, j ≠ i → Disjoint (curveTrace b.val) (curveTrace (D.axis j))) :
    actualCurveTraceIntersectionCount b (originalReferenceCuffCurve D i) ≠ 1 := by
  classical
  let C := actualReferencePantsCut R l P D
  let F := orderedCut Δ C.classes
  let hs := orderedCut_simple Δ C.classes C.simple
  let hd := orderedCut_disjoint Δ C.classes C.disjoint
  let a := originalReferenceCuffCurve D i
  let c := C.classes i
  let β := peripheralCuspClassEquiv R.val l P
  let hf := actual_reference_native_finite_area R l
  have hc : c ∈ F := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hSide₀ := actual_ordered_nonloop_distinct_signed_sides Δ C.classes C.injective C.simple
    C.disjoint hf β i hNonloop
  have hSide : ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, false)).1 ≠
      ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, true)).1 := hSide₀
  intro hOne
  change actualCurveTraceIntersectionCount b a = 1 at hOne
  have hNe : curveTrace b.val ≠ curveTrace a.val := by
    intro h
    simp [actualCurveTraceIntersectionCount,h] at hOne
  have hCard : (curveTrace b.val ∩ curveTrace a.val).ncard = 1 := by
    change Nat.card ↥(curveTrace b.val ∩ curveTrace a.val) = 1
    simpa only [actualCurveTraceIntersectionCount,hNe,ite_false] using hOne
  obtain ⟨p,hp⟩ := Set.ncard_eq_one.mp hCard
  have hpMem : p ∈ curveTrace b.val ∩ curveTrace a.val := hp.symm ▸ mem_singleton _
  obtain ⟨_,⟨s,rfl⟩,he⟩ := hpMem.1
  let B := axisToNative R.val l b.val
  have hOld := actual_native_reference_trace l D i
  change e '' Classes.trace Δ c = curveTrace a.val at hOld
  have hHitPL : e (π (B.axis s)) ∈ curveTrace a.val := by
    change projection R.val (b.val.axis s) ∈ curveTrace a.val
    rw [he]
    exact hpMem.2
  have hHit : π (B.axis s) ∈ Classes.trace Δ c := by
    rw [← hOld] at hHitPL
    exact (e).injective.mem_set_image.mp hHitPL
  have hSimple : InjOn (π ∘ B.axis) (Ico 0 B.period) :=
    fun _ hx _ hy h => b.property hx hy (congrArg e h)
  obtain ⟨x,hx,y,hy,hxy⟩ := actual_separating_cuff_target_contact_has_second_point Δ F hs hd
    c hc hSide B hSimple (actual_native_target_avoids_retained_reference l D i b hb) s hHit
  have hTraceB : e '' (π '' range B.axis) = curveTrace b.val := by rw [image_image]; rfl
  have hx' : e x ∈ curveTrace b.val ∩ curveTrace a.val :=
    ⟨hTraceB ▸ mem_image_of_mem _ hx.1,hOld ▸ mem_image_of_mem _ hx.2⟩
  have hy' : e y ∈ curveTrace b.val ∩ curveTrace a.val :=
    ⟨hTraceB ▸ mem_image_of_mem _ hy.1,hOld ▸ mem_image_of_mem _ hy.2⟩
  rw [hp] at hx' hy'
  exact hxy ((e).injective ((mem_singleton_iff.mp hx').trans (mem_singleton_iff.mp hy').symm))

/-- The actual A surgery decreases the target count in the full
reference, preserves every spectator, and leaves a nonloop new cuff. -/
theorem actual_separating_reference_cuff_decreases_target
    (D : ReferencePants R P g) (i : Fin m) (hNonloop : OriginalNativeCuffNonloop l D i)
    (b : ActualSimpleOriginalCurve R.val)
    (hb : ∀ j, j ≠ i → Disjoint (curveTrace b.val) (curveTrace (D.axis j)))
    (hThree : 3 ≤ actualCurveTraceIntersectionCount b (originalReferenceCuffCurve D i)) :
    ∃ E : ReferencePants R P g, OriginalGeometricPantsMove l D E ∧
      OriginalNativeCuffNonloop l E i ∧
      actualCurveTraceIntersectionCount b (originalReferenceCuffCurve E i) <
        actualCurveTraceIntersectionCount b (originalReferenceCuffCurve D i) ∧
      ∀ j, j ≠ i → E.axis j = D.axis j := by
  classical
  let C := actualReferencePantsCut R l P D
  let F := orderedCut Δ C.classes
  let hs := orderedCut_simple Δ C.classes C.simple
  let hd := orderedCut_disjoint Δ C.classes C.disjoint
  let c := C.classes i
  let β := peripheralCuspClassEquiv R.val l P
  let hf := actual_reference_native_finite_area R l
  have hc : c ∈ F := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let a := originalSimpleCurveOfNativeCuff l c (hs c hc)
  let old := originalReferenceCuffCurve D i
  have hOldTrace : curveTrace a.val = curveTrace old.val :=
    (originalSimpleCurveOfNativeCuff_trace l c (hs c hc)).trans
      (actual_native_reference_trace l D i)
  have hSameCount (w : ActualSimpleOriginalCurve R.val) :
      actualCurveTraceIntersectionCount w a = actualCurveTraceIntersectionCount w old := by
    simp only [actualCurveTraceIntersectionCount,hOldTrace]
  have hSide₀ := actual_ordered_nonloop_distinct_signed_sides Δ C.classes C.injective C.simple
    C.disjoint hf β i hNonloop
  have hSide : ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, false)).1 ≠
      ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, true)).1 := hSide₀
  obtain ⟨w,hTwo,hDecrease,hApart⟩ := actual_separating_two_gap_surgery_descends l
    F hs hd c hc hSide b (actual_native_target_avoids_retained_reference l D i b hb)
    ((hSameCount b).symm ▸ hThree)
  have hw (j : Fin m) (hj : j ≠ i) : Disjoint (curveTrace w.val) (curveTrace (D.axis j)) :=
    actual_native_reference_trace l D j ▸ hApart (C.classes j)
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) (fun h => hj (C.injective h))
  obtain ⟨E,hStep,hNonloop',hEi,hKeep⟩ :=
    exists_actual_two_hit_reference_four_ended_move l D i hNonloop w hw ((hSameCount w) ▸ hTwo)
  refine ⟨E,hStep,hNonloop',?_,hKeep⟩
  change actualCurveTraceIntersectionCount b (originalReferenceCuffCurve E i) <
    actualCurveTraceIntersectionCount b old
  have hEw : curveTrace (originalReferenceCuffCurve E i).val = curveTrace w.val :=
    congrArg curveTrace hEi
  have hSymmCount : actualCurveTraceIntersectionCount w b =
      actualCurveTraceIntersectionCount b (originalReferenceCuffCurve E i) := by
    by_cases hEq : curveTrace w.val = curveTrace b.val
    · simp [actualCurveTraceIntersectionCount,hEw,hEq]
    · simp only [actualCurveTraceIntersectionCount,hEw,hEq,Ne.symm hEq,ite_false]
      rw [inter_comm]
  exact hSymmCount ▸ (hSameCount b ▸ hDecrease)


include l in
/-- A target disjoint from all spectators and with zero intersection
count at the old cuff has that cuff's physical trace. -/
theorem actual_reference_target_count_zero_gives_old_trace
    (D : ReferencePants R P g) (i : Fin m) (b : ActualSimpleOriginalCurve R.val)
    (hb : ∀ j, j ≠ i → Disjoint (curveTrace b.val) (curveTrace (D.axis j)))
    (hZero : actualCurveTraceIntersectionCount b (originalReferenceCuffCurve D i) = 0) :
    curveTrace (D.axis i) = curveTrace b.val := by
  rcases (actual_curve_intersection_count_zero_iff l b (originalReferenceCuffCurve D i)).mp
    hZero with he | hDisj
  · exact he.symm
  · exfalso
    have hAvoid (j : Fin m) : Disjoint (curveTrace b.val) (curveTrace (D.axis j)) := by
      by_cases hj : j = i
      · exact hj.symm ▸ hDisj
      · exact hb j hj
    rcases actual_pants_cuff_intersection_or_member l D b.val b.property with
      ⟨j,hj⟩ | ⟨j,x,hx,hy⟩
    · let x := projection R.val (b.val.axis 0)
      have hx : x ∈ curveTrace b.val := mem_image_of_mem _ (mem_range_self _)
      exact Set.disjoint_left.mp (hAvoid j) hx (hj ▸ hx)
    · exact Set.disjoint_left.mp (hAvoid j) hx hy

/-- Every genuine target supported on the original four-ended chamber
is reached by an actual A-move path keeping all spectator axes. -/
theorem actual_four_ended_reference_pants_paths_to_target
    (D : ReferencePants R P g) (i : Fin m) (hNonloop : OriginalNativeCuffNonloop l D i)
    (b : ActualSimpleOriginalCurve R.val)
    (hb : ∀ j, j ≠ i → Disjoint (curveTrace b.val) (curveTrace (D.axis j))) :
    ∃ E : ReferencePants R P g,
      Relation.ReflTransGen (OriginalGeometricPantsMove l) D E ∧
      curveTrace (E.axis i) = curveTrace b.val ∧
      ∀ j, j ≠ i → E.axis j = D.axis j := by
  classical
  let count (D : ReferencePants R P g) :=
    actualCurveTraceIntersectionCount b (originalReferenceCuffCurve D i)
  have aux (k : ℕ) :
      ∀ (D₀ : ReferencePants R P g), count D₀ = k → OriginalNativeCuffNonloop l D₀ i →
        (∀ j, j ≠ i → Disjoint (curveTrace b.val) (curveTrace (D₀.axis j))) →
        ∃ E : ReferencePants R P g,
          Relation.ReflTransGen (OriginalGeometricPantsMove l) D₀ E ∧
          curveTrace (E.axis i) = curveTrace b.val ∧
          ∀ j, j ≠ i → E.axis j = D₀.axis j := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro D₀ he hLoop hApart
      by_cases hZ : k = 0
      · exact ⟨D₀,.refl,actual_reference_target_count_zero_gives_old_trace l D₀ i b hApart
          (he.trans hZ),fun _ _ => rfl⟩
      · by_cases hT : k = 2
        · obtain ⟨E,hStep,_,hNew,hKeep⟩ :=
            exists_actual_two_hit_reference_four_ended_move l D₀ i hLoop b hApart (he.trans hT)
          exact ⟨E,Relation.ReflTransGen.single hStep,congrArg curveTrace hNew,hKeep⟩
        · have hNotOne := actual_separating_reference_cuff_cannot_hit_once l D₀ i hLoop b hApart
          change count D₀ ≠ 1 at hNotOne
          have hThree : 3 ≤ count D₀ := by omega
          obtain ⟨E,hStep,hLoop',hLess,hKeep⟩ :=
            actual_separating_reference_cuff_decreases_target l D₀ i hLoop b hApart hThree
          have hLess' : count E < k := he ▸ hLess
          have hApart' (j : Fin m) (hj : j ≠ i) :
              Disjoint (curveTrace b.val) (curveTrace (E.axis j)) := by
            rw [hKeep j hj]
            exact hApart j hj
          obtain ⟨J,hPath,hEnd,hRetain⟩ := ih (count E) hLess' E rfl hLoop' hApart'
          exact ⟨J,(Relation.ReflTransGen.single hStep).trans hPath,hEnd,
            fun j hj => (hRetain j hj).trans (hKeep j hj)⟩
  exact aux (count D) D rfl hNonloop hb

end WP.V5.BoundaryRelabelProposal
