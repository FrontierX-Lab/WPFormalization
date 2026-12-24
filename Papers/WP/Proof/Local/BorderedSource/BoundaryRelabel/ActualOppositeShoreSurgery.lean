import Papers.WP.Proof.Geometry.ActualSignedShoreCornerStraightening
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSeparatingTwoGapSurgery
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualShorterCuffCorner

/-! A consecutive target segment between opposite signed shores gives
a genuine S replacement on the original surface with strict descent. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut SubgroupLoops

/-- If an entire original path period misses a distinct simple target,
its tightened original geodesic is also disjoint from that target. -/
theorem actual_geodesic_disjoint_of_period_avoids_trace {Γ : SurfaceGroup}
    (a b : ActualSimpleOriginalCurve Γ) (hne : curveTrace a.val ≠ curveTrace b.val)
    (G : C(ℝ, ℍ)) (hG : ∀ t, G (t + 1) = (a.val.deck : PSL2) • G t) (s : ℝ)
    (hAway : ∀ t ∈ Ioc s (s + 1), projection Γ (G t) ∉ curveTrace b.val) :
    Disjoint (curveTrace a.val) (curveTrace b.val) := by
  obtain ⟨f⟩ := actual_geodesic_intersections_embed_in_period_lift_lines a.val b.val hne G hG s
  apply Set.disjoint_left.mpr
  intro p hp hq
  let L := f ⟨p,hp,hq⟩
  obtain ⟨d,hD,z,hz,⟨q,hQ,rfl⟩⟩ := L.property
  obtain ⟨x,hx,he⟩ := hD ▸ hz
  exact hAway q hQ ⟨x,hx,(projection_smul Γ d x).symm.trans (congrArg (projection Γ) he)⟩

variable {R : CofiniteSurfaceGroup}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "π₀" => projection R.val
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
local notation "e" => WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l

set_option maxHeartbeats 1200000 in
-- The closing PSL corner and the original native shore use the same endpoint deck.
/-- An actual consecutive target arc that passes from one signed old cuff
shore to the other gives a single-crossing replacement. It strictly lowers
the target crossing number and retains all spectator cuffs. -/
theorem actual_opposite_shore_surgery_descends
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (π ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ k ∈ F, c ≠ k → Disjoint (Classes.trace Δ c) (Classes.trace Δ k))
    (c : Classes.Primitive Δ) (hc : c ∈ F) (b : ActualSimpleOriginalCurve R.val)
    (hAvoid : ∀ k ∈ F, k ≠ c → Disjoint (π '' range b.val.axis) (Classes.trace Δ k))
    (s t : ℝ) (hst : s < t) (hShort : t < s + b.val.period) (g j : Δ)
    (hg : b.val.axis s ∈ axisLift Δ c g) (hj : b.val.axis t ∈ axisLift Δ c j)
    (hOpp : cutLiftSide Δ (b.val.axis ((s + t) / 2)) c g ≠
      cutLiftSide Δ (b.val.axis ((s + t) / 2)) c j)
    (hApart : Disjoint ((π₀ ∘ b.val.axis) '' Ioo s t)
      (curveTrace (originalSimpleCurveOfNativeCuff l c (hs c hc)).val))
    (hInj : InjOn (π₀ ∘ b.val.axis) (Icc s t)) :
    let a := originalSimpleCurveOfNativeCuff l c (hs c hc)
    ∃ w : ActualSimpleOriginalCurve R.val, actualCurveTraceIntersectionCount w a = 1 ∧
      actualCurveTraceIntersectionCount w b < actualCurveTraceIntersectionCount a b ∧
      ∀ k ∈ F, k ≠ c → Disjoint (curveTrace w.val) (e '' Classes.trace Δ k) := by
  classical
  intro a
  have hOldTrace : curveTrace a.val = e '' Classes.trace Δ c :=
    originalSimpleCurveOfNativeCuff_trace l c (hs c hc)
  have hNe : curveTrace a.val ≠ curveTrace b.val := by
    intro he
    have hp : (s + t) / 2 ∈ Ioo s t := ⟨by linarith,by linarith⟩
    exact Set.disjoint_left.mp hApart ⟨_,hp,rfl⟩
      (he.symm ▸ mem_image_of_mem π₀ (mem_range_self ((s + t) / 2)))
  have hS : π₀ (b.val.axis s) ∈ curveTrace a.val := by
    rw [hOldTrace]
    exact mem_image_of_mem e ((projection_axisLift Δ c g).subset ⟨_,hg,rfl⟩)
  have hT : π₀ (b.val.axis t) ∈ curveTrace a.val := by
    rw [hOldTrace]
    exact mem_image_of_mem e ((projection_axisLift Δ c j).subset ⟨_,hj,rfl⟩)
  obtain ⟨J⟩ := exists_actual_shorter_cuff_corner l a b hNe s t hst hShort hS hT hApart hInj
  let q := b.val.axis ((s + t) / 2)
  let d := J.ending
  let δ := J.liftAtJoin
  have hFirst₀ : J.F 0 = b.val.axis s := by simpa using J.first_arm 0 (by norm_num)
  have hEnd₀ : d • b.val.axis s ∈ axisLift Δ c δ := by
    change (d : SL(2, ℝ)) • b.val.axis s ∈ axisLift Δ c δ
    rw [← hFirst₀,← J.end_eq, J.second_arm 1 (by norm_num)]
    exact ⟨_,mem_range_self (f := (Classes.representative Δ c).axis) _,rfl⟩
  have hEnd₁ : d • b.val.axis s ∈ axisLift Δ c (d*g) := by
    rw [← original_cutAxisLift_translate]
    exact mem_image_of_mem _ hg
  have hLast₀ : b.val.axis t ∈ axisLift Δ c δ :=
    ⟨_,mem_range_self (f := (Classes.representative Δ c).axis) J.u,J.join_eq⟩
  have hLast : b.val.axis t ∈ axisLift Δ c (d*g) :=
    (axisLift_eq_of_meet Δ c (hs c hc) δ (d*g) ⟨_,hEnd₀,hEnd₁⟩) ▸ hLast₀
  have hJ : axisLift Δ c j = axisLift Δ c (d*g) :=
    axisLift_eq_of_meet Δ c (hs c hc) j (d*g) ⟨_,hj,hLast⟩
  have hOff : π q ∉ Classes.trace Δ c := by
    intro he
    apply Set.disjoint_left.mp hApart ⟨(s + t) / 2,⟨by linarith,by linarith⟩,rfl⟩
    rw [hOldTrace]
    exact mem_image_of_mem e he
  have hOpp' : cutLiftSide Δ q c g ≠ cutLiftSide Δ q c (d*g) := by
    rw [← original_same_line_cut_sign Δ c j (d*g) hJ q]
    exact hOpp
  obtain ⟨side,hNest,hq₀,hq₁⟩ := actual_opposite_shore_arc_gives_nested_advance
    Δ F hs c hc b.val.axis b.val.isometry s t hst g d hg hLast hOff hOpp'
  have hHyp := actual_strict_nested_cut_deck_is_hyperbolic Δ F hs hd c hc g d side q hNest hq₀ hq₁
  obtain ⟨w,G,hDeck,hG,hFirst,hSecond,hUpper,hReduce⟩ :=
    actual_shorter_cuff_corner_straightens_to_descent_and_period l a b s t hst hApart J hHyp
  let f := projectedLoop Δ J.F d J.end_eq
  obtain ⟨A₀,hA₀,_,_,hRawNe,hRawHit⟩ := actual_nested_shore_simple_corner_straightens
    Δ F hs hd c hc f J.simple J.F rfl d J.end_eq g side q hNest hq₀ hq₁
  let A := axisToNative R.val l w.val
  have hA : A.deck = deckEquiv Δ d := by
    change (axisDeckEquiv R.val l).symm w.val.deck = deckEquiv Δ d
    rw [hDeck]
    apply (axisDeckEquiv R.val l).injective
    simp [axisDeckEquiv,d]
  have hAxis := (representedAxis_range_eq Δ A d hHyp hA).trans
    (representedAxis_range_eq Δ A₀ d hHyp hA₀).symm
  have hNewTrace : curveTrace w.val = e '' (π '' range A₀.axis) := by
    rw [← hAxis,image_image]
    rfl
  have hNewNe : curveTrace w.val ≠ curveTrace a.val := by
    rw [hNewTrace,hOldTrace]
    exact fun h => hRawNe ((Set.image_eq_image (e).injective).mp h)
  have hHit : (curveTrace w.val ∩ curveTrace a.val).Nonempty := by
    obtain ⟨x,hx,hy⟩ := hRawHit
    rw [hNewTrace,hOldTrace]
    exact ⟨e x,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  have hLower : 1 ≤ actualCurveTraceIntersectionCount w a := by
    rw [actualCurveTraceIntersectionCount,ite_eq_right hNewNe]
    have : Finite ↥(curveTrace w.val ∩ curveTrace a.val) :=
      (actual_distinct_cuff_trace_intersection_finite l w.val a.val hNewNe).to_subtype
    have : Nonempty ↥(curveTrace w.val ∩ curveTrace a.val) := hHit.to_subtype
    exact Nat.card_pos
  refine ⟨w,le_antisymm hUpper hLower,hReduce,?_⟩
  intro k hk hkc
  let v := originalSimpleCurveOfNativeCuff l k (hs k hk)
  have hV : curveTrace v.val = e '' Classes.trace Δ k :=
    originalSimpleCurveOfNativeCuff_trace l k (hs k hk)
  have hAvoidOld : Disjoint (curveTrace a.val) (curveTrace v.val) := by
    rw [hOldTrace,hV]
    exact Set.disjoint_image_of_injective (e).injective (hd c hc k hk hkc.symm)
  have hNeK : curveTrace w.val ≠ curveTrace v.val := by
    intro he
    rw [he] at hHit
    exact (Set.not_disjoint_iff_nonempty_inter.mpr hHit) hAvoidOld.symm
  rw [← hV]
  apply actual_geodesic_disjoint_of_period_avoids_trace w v hNeK G hG 0
  intro r hr
  have hr' : r ≤ 1 := by simpa only [zero_add] using hr.2
  by_cases h : r ≤ 1 / 2
  · rw [hFirst r ⟨hr.1.le,h⟩,hV]
    rintro ⟨p,hp,he⟩
    have he' : p = π (b.val.axis (s + 2 * r * (t - s))) := (e).injective he
    exact Set.disjoint_left.mp (hAvoid k hk hkc) ⟨_,mem_range_self _,he'.symm⟩ hp
  · rw [hSecond r ⟨(lt_of_not_ge h).le,hr'⟩]
    change projection R.val ((l.equivalence J.liftAtJoin) • _) ∉ _
    rw [projection_smul]
    exact fun he => Set.disjoint_left.mp hAvoidOld
      (mem_image_of_mem _ (mem_range_self _)) he

end WP.V5.BoundaryRelabelProposal
