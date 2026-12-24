import Papers.WP.Proof.Geometry.ActualSignedShoreCornerStraightening
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTwoGapSurgeryArcSelection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualAxisCornerPaths
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCornerIntersectionDescent
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCornerLoopStraightening
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSeparatingCornerUpper
import Papers.WP.Proof.Local.CoreEndsDictionary.BoundaryLabels

/-! A two-gap surgery in the original separating-cuff chamber gives a
genuine two-crossing A replacement with strictly fewer target hits. -/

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

variable {R : CofiniteSurfaceGroup}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "π₀" => projection R.val
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
local notation "e" => WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph R.val l

omit [DiscreteTopology l.group] in
/-- A labelled native simple cuff as an actual original ambient curve,
using the same primitive geodesic and the fixed coherent group lift. -/
def originalSimpleCurveOfNativeCuff (c : Classes.Primitive Δ)
    (hs : InjOn (π ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c))) :
    ActualSimpleOriginalCurve R.val :=
  ⟨axisToPSL R.val l (Classes.representative Δ c),
    fun _ hx _ hy he => hs hx hy ((e).injective he)⟩

omit [DiscreteTopology l.group] in
/-- The chosen physical curve reads the literal original native trace. -/
theorem originalSimpleCurveOfNativeCuff_trace (c : Classes.Primitive Δ)
    (hs : InjOn (π ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c))) :
    curveTrace (originalSimpleCurveOfNativeCuff l c hs).val = e '' Classes.trace Δ c := by
  rw [Classes.trace,image_image]
  rfl

set_option maxHeartbeats 1650000 in
-- The A surgery uses the actual closed corner, both lift-line counts, and the exact finitary budget.
/-- In the original cut along a separating cuff, a target disjoint from
all other old cuffs and with at least three hits admits a true two-crossing
replacement with fewer target hits. The replacement is disjoint from
the same spectator cuffs. -/
theorem actual_separating_two_gap_surgery_descends
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (π ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ k ∈ F, c ≠ k → Disjoint (Classes.trace Δ c) (Classes.trace Δ k))
    (c : Classes.Primitive Δ) (hc : c ∈ F)
    (hDifferent : ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, false)).1 ≠
      ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, true)).1)
    (b : ActualSimpleOriginalCurve R.val)
    (hAvoid : ∀ k ∈ F, k ≠ c → Disjoint (π '' range b.val.axis) (Classes.trace Δ k))
    (hThree : 3 ≤ actualCurveTraceIntersectionCount b
      (originalSimpleCurveOfNativeCuff l c (hs c hc))) :
    let a := originalSimpleCurveOfNativeCuff l c (hs c hc)
    ∃ w : ActualSimpleOriginalCurve R.val, actualCurveTraceIntersectionCount w a = 2 ∧
      actualCurveTraceIntersectionCount w b < actualCurveTraceIntersectionCount b a ∧
      ∀ k ∈ F, k ≠ c → Disjoint (curveTrace w.val) (e '' Classes.trace Δ k) := by
  classical
  let a := originalSimpleCurveOfNativeCuff l c (hs c hc)
  obtain ⟨s,m,t,u,v,K,hsm,hmt,hShort,hS,hM,hT,hOnly,hU,hV,hDiff,hSmall,hApart,hCount,hBudget⟩ :=
    exists_actual_two_gap_surgery_arc l a b hThree
  obtain ⟨δ,ρ,d,hEnd,hSimple,hFirst₀,hSecond₀,hAlign⟩ :=
    exists_actual_two_axis_corner_loop_of_disjoint_arms l a b s t u v (hsm.trans hmt)
      hShort hDiff hSmall hU hV hApart
  have hOldTrace : curveTrace a.val = e '' Classes.trace Δ c :=
    originalSimpleCurveOfNativeCuff_trace l c (hs c hc)
  have hOldLift (x : ℝ) (hx : π₀ (b.val.axis x) ∈ curveTrace a.val) :
      ∃ g : Δ, b.val.axis x ∈ axisLift Δ c g := by
    rw [hOldTrace] at hx
    obtain ⟨p,hp,he⟩ := hx
    have he' : p = π (b.val.axis x) := (e).injective he
    obtain ⟨z,hz,he''⟩ := hp
    obtain ⟨g,hg⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Δ z
      (b.val.axis x)).mp (he''.trans he')
    exact ⟨g,z,hz,hg⟩
  obtain ⟨g,hg⟩ := hOldLift s hS
  obtain ⟨j,hj⟩ := hOldLift m hM
  have hρ₀ : ρ 0 = b.val.axis s := by simpa using hFirst₀ 0 (by norm_num)
  have hρ₁ : ρ 1 = (δ : SL(2, ℝ)) • a.val.axis v := by
    have h := hSecond₀ 1 (by norm_num)
    change ρ 1 = (δ : SL(2, ℝ)) • a.val.axis (u+(2*1-1)*(v-u)) at h
    rwa [show u+(2*1-1)*(v-u) = v by ring] at h
  have hδ : d • b.val.axis s ∈ axisLift Δ c δ := by
    change (d : SL(2, ℝ)) • b.val.axis s ∈ axisLift Δ c δ
    rw [← hρ₀,← hEnd,hρ₁]
    exact ⟨_,mem_range_self (f := (Classes.representative Δ c).axis) v,rfl⟩
  have hContact : b.val.axis t ∈ axisLift Δ c δ :=
    ⟨_,mem_range_self (f := (Classes.representative Δ c).axis) u,hAlign⟩
  have hTranslate : d • b.val.axis s ∈ axisLift Δ c (d*g) := by
    rw [← original_cutAxisLift_translate]
    exact mem_image_of_mem _ hg
  have hLast : b.val.axis t ∈ axisLift Δ c (d*g) :=
    (axisLift_eq_of_meet Δ c (hs c hc) δ (d*g) ⟨_,hδ,hTranslate⟩) ▸ hContact
  have hBefore (x : ℝ) (hx : x ∈ Ioo s m) : π₀ (b.val.axis x) ∉ curveTrace a.val := by
    intro he
    exact hx.2.ne (hOnly x ⟨hx.1,hx.2.trans hmt⟩ he)
  have hAfter (x : ℝ) (hx : x ∈ Ioo m t) : π₀ (b.val.axis x) ∉ curveTrace a.val := by
    intro he
    exact hx.1.ne (hOnly x ⟨hsm.trans hx.1,hx.2⟩ he).symm
  have hGap (x : ℝ) (hx : π₀ (b.val.axis x) ∉ curveTrace a.val) :
      π (b.val.axis x) ∉ cutTrace Δ F := by
    rintro ⟨k,hk,he⟩
    by_cases h : k = c
    · rw [hOldTrace] at hx
      exact hx (mem_image_of_mem e (h ▸ he))
    · exact Set.disjoint_left.mp (hAvoid k hk h) (mem_image_of_mem _ (mem_range_self x)) he
  obtain ⟨bb,h₁,h₂,hq₀,hq₀',hq₁,hq₁'⟩ :=
    actual_two_consecutive_separating_cuff_arcs_give_nested_shores Δ F hs hd c hc hDifferent
      b.val.axis b.val.isometry s m t hsm hmt g j d hg hj hLast
      (fun x hx => hGap x (hBefore x hx)) (fun x hx => hGap x (hAfter x hx))
  have hNest := h₂.trans h₁
  have hQ := fun h => hq₀' (h₂ h)
  let q₀ := b.val.axis ((s+m)/2)
  let q₁ := b.val.axis ((m+t)/2)
  have hHyp := actual_strict_nested_cut_deck_is_hyperbolic Δ F hs hd c hc g d bb q₀ hNest hq₀ hQ
  let f := projectedLoop Δ ρ d hEnd
  obtain ⟨w,G,hDeck,hG,hPoints⟩ := actual_simple_primitive_axis_with_original_loop_period l
    f hSimple ρ (fun _ => rfl) d hEnd hHyp
  let A := axisToNative R.val l w.val
  have hADeck : A.deck = deckEquiv Δ d := by
    change (axisDeckEquiv R.val l).symm w.val.deck = deckEquiv Δ d
    rw [hDeck]
    apply (axisDeckEquiv R.val l).injective
    simp [axisDeckEquiv]
  have hASimple : InjOn (π ∘ A.axis) (Ico 0 A.period) :=
    fun _ hx _ hy h => w.property hx hy (congrArg e h)
  obtain ⟨A₀,hA₀,_,_,hNe₀,_⟩ :=
    actual_nested_shore_simple_corner_straightens Δ F hs hd c hc f hSimple ρ rfl d hEnd
      g bb q₀ hNest hq₀ hQ
  have hAeq := (representedAxis_range_eq Δ A d hHyp hADeck).trans
    (representedAxis_range_eq Δ A₀ d hHyp hA₀).symm
  have hNeRaw : π '' range A.axis ≠ Classes.trace Δ c := by rwa [hAeq]
  have hNewTrace : curveTrace w.val = e '' (π '' range A.axis) := by rw [image_image]; rfl
  have hNe : curveTrace w.val ≠ curveTrace a.val := by
    rw [hNewTrace,hOldTrace]
    exact fun h => hNeRaw ((Set.image_eq_image (e).injective).mp h)
  have hRawEnd : (deckEquiv Δ).symm A.deck = d := by rw [hADeck,MulEquiv.symm_apply_apply]
  have hLowerRaw := actual_simple_primitive_two_nested_shores_cross_twice_or_more Δ F c hc
    (hs c hc) A hASimple g j bb q₀ q₁ h₁
    (by rwa [hRawEnd]) hq₀ hq₀' hq₁ (by rwa [hRawEnd])
  have hLower : 2 ≤ actualCurveTraceIntersectionCount w a := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hLowerRaw
    have hx' : e x ∈ curveTrace w.val ∩ curveTrace a.val := by
      rw [hNewTrace,hOldTrace]
      exact ⟨mem_image_of_mem _ hx.1,mem_image_of_mem _ hx.2⟩
    have hy' : e y ∈ curveTrace w.val ∩ curveTrace a.val := by
      rw [hNewTrace,hOldTrace]
      exact ⟨mem_image_of_mem _ hy.1,mem_image_of_mem _ hy.2⟩
    let q : Fin 2 → ↥(curveTrace w.val ∩ curveTrace a.val) :=
      Fin.cases ⟨e x,hx'⟩ (fun _ => ⟨e y,hy'⟩)
    have hInj : Injective q := by
      intro i j he
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hxy ((e).injective (congrArg Subtype.val he))).elim
      · exact (hxy ((e).injective (congrArg Subtype.val he.symm))).elim
      · rfl
    let : Finite ↥(curveTrace w.val ∩ curveTrace a.val) :=
      (actual_distinct_cuff_trace_intersection_finite l w.val a.val hNe).to_subtype
    have hNN := Nat.card_le_card_of_injective q hInj
    simpa only [Nat.card_fin,actualCurveTraceIntersectionCount,hNe,ite_false] using hNN
  have hFirst (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (1/2)) :
      G z = b.val.axis (s+2*z*(t-s)) := by
    let z' : I := ⟨z,⟨hz.1,by linarith [hz.2]⟩⟩
    exact (hPoints z').trans (hFirst₀ z' hz.2)
  have hSecond (z : ℝ) (hz : z ∈ Icc (1/2 : ℝ) 1) :
      G z = (l.equivalence δ : PSL2) • a.val.axis (u+(2*z-1)*(v-u)) := by
    let z' : I := ⟨z,⟨by linarith [hz.1],hz.2⟩⟩
    exact (hPoints z').trans ((hSecond₀ z' hz.1).trans (lift_action _ l _ _).symm)
  have hPre : Disjoint ((π₀ ∘ b.val.axis) '' Ioo s m) (curveTrace a.val) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ h
    exact hBefore x hx h
  have hPost : Disjoint ((π₀ ∘ b.val.axis) '' Ioo m t) (curveTrace a.val) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ h
    exact hAfter x hx h
  have hUpper := actual_separating_corner_axis_intersections_with_cuff_le_two a b w G hG
    (l.equivalence δ) s m t u v hsm hmt hM hFirst hSecond hPre hPost
  have hNeB : curveTrace w.val ≠ curveTrace b.val := by
    intro h
    have he : actualCurveTraceIntersectionCount w a = actualCurveTraceIntersectionCount b a := by
      simp only [actualCurveTraceIntersectionCount,h]
    omega
  have hGSimple : InjOn (π₀ ∘ G) (Ico 0 1) := by
    intro x hx y hy hxy
    let x' : I := ⟨x,⟨hx.1,hx.2.le⟩⟩
    let y' : I := ⟨y,⟨hy.1,hy.2.le⟩⟩
    have hXY : f.map x' = f.map y' := by
      apply (e).injective
      change π₀ (ρ x') = π₀ (ρ y')
      rw [← hPoints x',← hPoints y']
      exact hxy
    exact congrArg Subtype.val (hSimple ⟨hx.1,hx.2⟩ ⟨hy.1,hy.2⟩ hXY)
  have hReduce := actual_corner_axis_intersections_le_shorter_arc_hits a b w hNeB G hG hGSimple
    (l.equivalence δ) s t u v (fun h => abs_pos.mp hDiff (sub_eq_zero.mpr h.symm))
    K hFirst hSecond hCount
  refine ⟨w,le_antisymm hUpper hLower,?_,?_⟩
  · change actualCurveTraceIntersectionCount w b < actualCurveTraceIntersectionCount b a
    omega
  intro k hk hkc
  let v' := originalSimpleCurveOfNativeCuff l k (hs k hk)
  have hvTrace : curveTrace v'.val = e '' Classes.trace Δ k :=
    originalSimpleCurveOfNativeCuff_trace l k (hs k hk)
  have hNeK : curveTrace w.val ≠ curveTrace v'.val := by
    intro he
    have hBoth : (curveTrace w.val ∩ curveTrace a.val).Nonempty := by
      obtain ⟨x,hx,_,_,_⟩ := hLowerRaw
      rw [hNewTrace,hOldTrace]
      exact ⟨e x,mem_image_of_mem _ hx.1,mem_image_of_mem _ hx.2⟩
    have hD := Set.disjoint_image_of_injective (e).injective (hd k hk c hc hkc)
    rw [← hvTrace,← hOldTrace,← he] at hD
    exact (Set.not_disjoint_iff_nonempty_inter.mpr hBoth) hD
  rw [← hvTrace]
  obtain ⟨embed⟩ :=
    actual_geodesic_intersections_embed_in_period_lift_lines w.val v'.val hNeK G hG 0
  refine Set.disjoint_left.mpr ?_
  intro x hx hv
  let L := embed ⟨x,hx,hv⟩
  obtain ⟨d',hLine,z,hzLine,⟨r,hr,rfl⟩⟩ := L.property
  obtain ⟨p,hp,he⟩ := hLine ▸ hzLine
  have hHit : π₀ (G r) ∈ curveTrace v'.val :=
    ⟨p,hp,(projection_smul R.val d' p).symm.trans (congrArg π₀ he)⟩
  have hr' : r ≤ 1 := by simpa only [zero_add] using hr.2
  by_cases h : r ≤ 1/2
  · rw [hFirst r ⟨hr.1.le,h⟩,hvTrace] at hHit
    obtain ⟨p,hp,he⟩ := hHit
    have he' : p = π (b.val.axis (s + 2*r*(t-s))) := (e).injective he
    exact Set.disjoint_left.mp (hAvoid k hk hkc)
      ⟨_,mem_range_self _,he'.symm⟩ hp
  · let z := a.val.axis (u+(2*r-1)*(v-u))
    have hP := projection_smul R.val (l.equivalence δ) z
    change π₀ ((l.equivalence δ : PSL2) • z) = π₀ z at hP
    rw [hSecond r ⟨(lt_of_not_ge h).le,hr'⟩,hP] at hHit
    have he : π₀ z ∈ curveTrace a.val := mem_image_of_mem _ (mem_range_self _)
    have hD := Set.disjoint_image_of_injective (e).injective (hd c hc k hk hkc.symm)
    rw [← hOldTrace,← hvTrace] at hD
    exact Set.disjoint_left.mp hD he hHit

end WP.V5.BoundaryRelabelProposal
