import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedFrontier
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcArea
import Papers.WP.Proof.Local.DeckPathBorel.Exists

/-! The actual red frontier in the original unit-period frame varies
jointly measurably with the strict finite source and any real abscissa. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.DeckPathBorel
open WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

local instance redGraphSL2MeasurableSpace : MeasurableSpace SL(2,ℝ) := borel SL(2,ℝ)
local instance redGraphSL2BorelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩

/-- Actual width-one red-bottom height above an arbitrary real abscissa
of the same finite cusp development. -/
def finiteOriginRedHeight (F : ClassicalFiniteGeometrySource) (q : StrictFiniteTree 0 × ℝ) : ℝ :=
  originRedHeight (F.realize q.1).cusps.lift.group (finiteOriginUnitFrame q.1 (F.realize q.1)) q.2

private theorem finiteOriginRedHeight_nonneg (F : ClassicalFiniteGeometrySource)
    (q : StrictFiniteTree 0 × ℝ) : 0 ≤ finiteOriginRedHeight F q := by
  let R := F.realize q.1
  let : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
  let : IsCancelSMul R.cusps.lift.group ℍ := R.cusps.free
  obtain ⟨a,ha,hFrame⟩ := finiteOriginUnitFrame_primitive q.1 R
  exact originRedHeight_nonnegative _ _ a ha hFrame q.2

private theorem measurableSet_finiteOriginRedHeight_pos_threshold
    (F : ClassicalFiniteGeometrySource) (r : ℝ) (hr : 0 < r) :
    MeasurableSet (finiteOriginRedHeight F ⁻¹' Ioi r) := by
  let X := StrictFiniteTree 0 × ℝ
  let P (q : X) := finiteOriginUnitFrame q.1 (F.realize q.1)
  let z (q : X) : ℍ := ⟨⟨q.2,r⟩,hr⟩
  let Γ (q : X) := (finiteCofiniteGroup F q.1).val
  let aPoint (p : X × PSL2) :=
    (P p.1)⁻¹ • (p.2 • (P p.1 • z p.1))
  let B : Set (X × PSL2) := {p | r < (aPoint p).im}
  have hΓ : Measurable Γ := measurable_subtype_coe.comp
    ((measurable_finiteCofiniteGroup F).comp measurable_fst)
  have hP : Measurable P := (measurable_finiteOriginUnitFrame F).comp measurable_fst
  have hz : Measurable z := by
    apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_snd.prodMk measurable_const)
  have hAP : Measurable aPoint := (hP.inv.comp measurable_fst).smul
    (measurable_snd.smul ((hP.smul hz).comp measurable_fst))
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (UpperHalfPlane.continuous_im.measurable.comp hAP)
  have hDeck := measurableSet_exists_deck Γ hΓ B hB
  have heq : finiteOriginRedHeight F ⁻¹' Ioi r =
      {q : X | ∃ a : PSL2, a ∈ (Γ q).val.group ∧ (q,a) ∈ B} := by
    ext q
    let R := F.realize q.1
    let l := R.cusps.lift
    let : DiscreteTopology l.group := R.cusps.discrete
    let : IsCancelSMul l.group ℍ := R.cusps.free
    obtain ⟨a,ha,hFrame⟩ := finiteOriginUnitFrame_primitive q.1 R
    have hCell : z q ∈ originHeightCell l.group (P q) ↔ finiteOriginRedHeight F q ≤ r :=
      originHeightCell_mem_iff_redHeight l.group (P q) a ha hFrame (z q)
    have hMove (b : l.group) :
        aPoint (q,l.equivalence b) = inFrame (P q) (b : SL(2,ℝ)) • z q := by
      change (P q)⁻¹ • ((l.equivalence b : PSL2) • (P q • z q)) = _
      calc
        _ = (P q)⁻¹ • ((b : SL(2,ℝ)) • (P q • z q)) :=
          congrArg (fun w : ℍ => (P q)⁻¹ • w) (lift_action (Γ q) l b (P q • z q))
        _ = _ := by simp only [inFrame,mul_smul]
    change r < finiteOriginRedHeight F q ↔ ∃ a : PSL2, a ∈ (Γ q).val.group ∧ (q,a) ∈ B
    rw [← not_le, ← hCell]
    change (¬∀ b : l.group, (inFrame (P q) (b : SL(2,ℝ)) • z q).im ≤ r) ↔ _
    simp only [not_forall,not_le]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨l.equivalence b,(l.equivalence b).property,by
        change r < (aPoint (q,l.equivalence b)).im
        rwa [hMove]⟩
    · rintro ⟨b,hb,hB⟩
      let u := l.equivalence.symm (⟨b,hb⟩ : Deck (Γ q))
      have hu : (l.equivalence u : PSL2) = b :=
        congrArg Subtype.val (l.equivalence.apply_symm_apply _)
      refine ⟨u,?_⟩
      rw [←hMove,hu]
      exact hB
  exact heq ▸ hDeck

/-- The exact red-frontier height is jointly Borel for the original
strict finite tree and any horizontal location, including seam points. -/
theorem measurable_finiteOriginRedHeight (F : ClassicalFiniteGeometrySource) :
    Measurable (finiteOriginRedHeight F) := by
  apply measurable_of_Ioi
  intro r
  by_cases hr : r < 0
  · have hrall : finiteOriginRedHeight F ⁻¹' Ioi r = univ := by
      ext q
      exact iff_of_true (hr.trans_le (finiteOriginRedHeight_nonneg F q)) (mem_univ q)
    rw [hrall]
    exact MeasurableSet.univ
  · let Q := {q : ℚ // r < (q:ℝ)}
    have heq : finiteOriginRedHeight F ⁻¹' Ioi r =
        ⋃ q : Q, finiteOriginRedHeight F ⁻¹' Ioi (q.val:ℝ) := by
      ext p
      rw [mem_iUnion]
      constructor
      · intro hp
        obtain ⟨q,hq,hpq⟩ := exists_rat_btwn (show r < finiteOriginRedHeight F p from hp)
        exact ⟨⟨q,hq⟩,hpq⟩
      · rintro ⟨q,hq⟩
        exact q.property.trans (show (q.val:ℝ) < finiteOriginRedHeight F p from hq)
    rw [heq]
    exact MeasurableSet.iUnion (fun q =>
      measurableSet_finiteOriginRedHeight_pos_threshold F _ ((le_of_not_gt hr).trans_lt q.property))

/-- The genuine red point at positive height in the same origin frame. -/
def finiteOriginRedPoint (F : ClassicalFiniteGeometrySource)
    (q : {q : StrictFiniteTree 0 × ℝ // 0 < finiteOriginRedHeight F q}) : ℍ :=
  ⟨⟨q.val.2,finiteOriginRedHeight F q.val⟩,q.property⟩

theorem measurable_finiteOriginRedPoint (F : ClassicalFiniteGeometrySource) :
    Measurable (finiteOriginRedPoint F) := by
  apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    ((measurable_snd.comp measurable_subtype_coe).prodMk
      ((measurable_finiteOriginRedHeight F).comp measurable_subtype_coe))

theorem finiteOriginRedPoint_mem_actual_frontier (F : ClassicalFiniteGeometrySource)
    (q : {q : StrictFiniteTree 0 × ℝ // 0 < finiteOriginRedHeight F q}) :
    let R := F.realize q.val.1
    finiteOriginRedPoint F q ∈ frontier
      (originHeightCell R.cusps.lift.group (finiteOriginUnitFrame q.val.1 R)) := by
  intro R
  let : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
  let : IsCancelSMul R.cusps.lift.group ℍ := R.cusps.free
  obtain ⟨a,ha,hFrame⟩ := finiteOriginUnitFrame_primitive q.val.1 R
  rw [frontier_originHeightCell_eq_red_graph _ _ a ha hFrame]
  rfl

/-- The actual vertical projection is Borel on the jointly measurable
positive-height set of original tree and area inputs. -/
theorem measurable_finiteOriginAreaRedProjection (F : ClassicalFiniteGeometrySource) :
    let x (q : StrictFiniteTree 0 × ℍ) :=
      (((finiteOriginUnitFrame q.1 (F.realize q.1))⁻¹) • finiteOriginLift F q).re
    Measurable (fun q : {q : StrictFiniteTree 0 × ℍ // 0 < finiteOriginRedHeight F (q.1,x q)} =>
      finiteOriginRedPoint F ⟨(q.val.1,x q.val),q.property⟩) := by
  intro x
  exact (measurable_finiteOriginRedPoint F).comp
    (((measurable_fst.prodMk (measurable_finiteOriginLiftAbscissa F)).comp
      measurable_subtype_coe).subtype_mk)

/-- A full-area point has a genuine vertical projection on the positive
physical red frontier in the original development. Its distance is the
exact original vertical depth before rounding contour time. -/
theorem finiteOriginRedPoint_ae_on_original_area (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    ∀ᵐ z ∂fullAreaUpstairsKernel (finiteCofiniteGroup F t),
      let w := P⁻¹ • finiteOriginLift F (t,z)
      ∃ hPos : 0 < finiteOriginRedHeight F (t,w.re),
        let b := finiteOriginRedPoint F ⟨(t,w.re),hPos⟩
        b ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
          finiteOriginVerticalDepth F t z = dist w b := by
  intro R P
  refine (finiteOrigin_actual_fullArea_vertical_depth_law F t).2.1.mono ?_
  intro z hz
  let w : ℍ := P⁻¹ • finiteOriginLift F (t,z)
  change ∃ b : ℍ, b.re = w.re ∧ b.im = originRedHeight R.cusps.lift.group P w.re ∧
    finiteOriginVerticalDepth F t z = dist w b at hz
  change (∃ hPos : 0 < finiteOriginRedHeight F (t,w.re), _)
  obtain ⟨b,hx,hy,hDist⟩ := hz
  have hPos : 0 < finiteOriginRedHeight F (t,w.re) := by
    change 0 < originRedHeight R.cusps.lift.group P w.re
    exact hy ▸ b.im_pos
  let q : {q : StrictFiniteTree 0 × ℝ // 0 < finiteOriginRedHeight F q} := ⟨(t,w.re),hPos⟩
  have hEq : finiteOriginRedPoint F q = b := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change w.re = b.re
      exact hx.symm
    · change originRedHeight R.cusps.lift.group P w.re = b.im
      exact hy.symm
  refine ⟨hPos,?_⟩
  change (finiteOriginRedPoint F q ∈ frontier (originHeightCell R.cusps.lift.group P)) ∧
    finiteOriginVerticalDepth F t z = dist w (finiteOriginRedPoint F q)
  exact ⟨finiteOriginRedPoint_mem_actual_frontier F q, by rwa [hEq]⟩

end WP.V5.Brownian.BC
