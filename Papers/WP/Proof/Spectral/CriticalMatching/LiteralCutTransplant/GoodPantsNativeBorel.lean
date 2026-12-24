import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SeparationBorel
import Papers.WP.Proof.Geometry.ActualCutNeighborhood.SameImage
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPants

/-! Borel tests for the actual exterior tube and distance between physical
sides. They use the same quotient group and literal lifted cut chambers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.DeckPathBorel
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.WordGraphBorel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut

private theorem waistLiftSide_nonempty (p : WaistSideRoot) : (waistLiftSide p).Nonempty :=
  ⟨p.val.2,mem_connectedComponentIn p.property.2.2⟩

/-- Membership in the lift of the actual open side is a joint Borel test. -/
theorem measurableSet_native_waist_lift :
    MeasurableSet {p : WaistSideRoot × ℍ | p.2 ∈ waistLiftSide p.1} := by
  have hr : Measurable (fun p : WaistSideRoot × ℍ => p.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  convert measurableSet_clearWaistChord.preimage
    ((measurable_fst.comp hr).prodMk ((measurable_snd.comp hr).prodMk measurable_snd)) using 1
  ext p
  exact (clearWaistChord_iff_lift_component p.1.val.1.1 p.1.val.1.2
    p.1.property.2.1 p.1.val.2 p.2).symm

private theorem exists_dense_point_lt {D U : Set ℍ} (hD : Dense D) (hU : IsOpen U)
    (x : ℍ) (R : ℝ) (h : ∃ y ∈ U, dist x y < R) :
    ∃ y ∈ D, y ∈ U ∧ dist x y < R := by
  obtain ⟨y,hy,hyR⟩ := h
  have hN : (U ∩ ball x R).Nonempty := ⟨y,hy,by rwa [mem_ball,dist_comm]⟩
  obtain ⟨z,hz,hzD⟩ := hD.inter_open_nonempty _ (hU.inter isOpen_ball) hN
  exact ⟨z,hzD,hz.1,by simpa only [mem_ball,dist_comm] using hz.2⟩

/-- Distance to the true closed lift uses a fixed countable dense set,
restricted to the actual open chamber. -/
theorem measurableSet_infDist_native_waist_lift_lt :
    MeasurableSet {p : (WaistSideRoot × ℍ) × ℝ |
      infDist p.1.2 (closure (waistLiftSide p.1.1)) < p.2} := by
  obtain ⟨D,hDc,hD⟩ := TopologicalSpace.exists_countable_dense ℍ
  let C (y : ℍ) : Set ((WaistSideRoot × ℍ) × ℝ) :=
    {p | y ∈ waistLiftSide p.1.1 ∧ dist p.1.2 y < p.2}
  have hEq : {p : (WaistSideRoot × ℍ) × ℝ |
      infDist p.1.2 (closure (waistLiftSide p.1.1)) < p.2} = ⋃ y ∈ D, C y := by
    ext p
    rw [mem_ofPred_eq,infDist_closure,infDist_lt_iff (waistLiftSide_nonempty p.1.1)]
    simp only [mem_iUnion]
    constructor
    · intro h
      obtain ⟨y,hyD,hy,hyR⟩ := exists_dense_point_lt hD (isOpen_waistLiftSide p.1.1) p.1.2 p.2 h
      exact ⟨y,hyD,hy,hyR⟩
    · rintro ⟨y,_,hy,hyR⟩
      exact ⟨y,hy,hyR⟩
  rw [hEq]
  exact MeasurableSet.biUnion hDc fun y _ =>
    (measurableSet_native_waist_lift.preimage (measurable_fst.fst.prodMk measurable_const)).inter
      (measurableSet_lt (measurable_fst.snd.dist measurable_const) measurable_snd)

/-- Collision of the literal exterior tube by an element outside the
stabilizer of its chamber. All objects are in the same source group. -/
def nativeWaistTubeCollision (p : WaistSideRoot) (R : ℝ) : Prop :=
  ∃ g : PSL2, g ∈ p.val.1.1.val.group ∧ g ∉ waistSideStabilizer p ∧
    ∃ x : ℍ, infDist x (closure (waistLiftSide p)) < R ∧
      infDist (g • x) (closure (waistLiftSide p)) < R

theorem measurableSet_native_waist_tube_collision :
    MeasurableSet {p : WaistSideRoot × ℝ | nativeWaistTubeCollision p.1 p.2} := by
  obtain ⟨D,hDc,hD⟩ := TopologicalSpace.exists_countable_dense ℍ
  let S := (WaistSideRoot × ℝ) × PSL2
  let C (x : ℍ) : Set S := {p |
    infDist x (closure (waistLiftSide p.1.1)) < p.1.2 ∧
    infDist (p.2 • x) (closure (waistLiftSide p.1.1)) < p.1.2}
  have hC (x : ℍ) : MeasurableSet (C x) := by
    have hx : Measurable (fun p : S => ((p.1.1,x),p.1.2)) :=
      (measurable_fst.fst.prodMk measurable_const).prodMk measurable_fst.snd
    have hdx : Measurable (fun p : S => ((p.1.1,p.2 • x),p.1.2)) :=
      (measurable_fst.fst.prodMk (measurable_snd.smul measurable_const)).prodMk measurable_fst.snd
    let N : Set ((WaistSideRoot × ℍ) × ℝ) :=
      {p | infDist p.1.2 (closure (waistLiftSide p.1.1)) < p.2}
    have hN : MeasurableSet N := measurableSet_infDist_native_waist_lift_lt
    change MeasurableSet ((fun p : S => ((p.1.1,x),p.1.2)) ⁻¹' N ∩
      (fun p : S => ((p.1.1,p.2 • x),p.1.2)) ⁻¹' N)
    exact (hN.preimage hx).inter (hN.preimage hdx)
  have hMove : Measurable (fun p : S => waistSideGroup p.1.1) :=
    measurable_waistSideGroup.comp measurable_fst.fst
  let E : Set S := {p | p.2 ∉ waistSideStabilizer p.1.1} ∩ ⋃ x ∈ D, C x
  have hE : MeasurableSet E :=
    (measurableSet_deckMembership.preimage (hMove.prodMk measurable_snd)).compl.inter
      (MeasurableSet.biUnion hDc fun x _ => hC x)
  have h := measurableSet_exists_deck (fun p : WaistSideRoot × ℝ => p.1.val.1.1)
    (measurable_fst.fst.comp (measurable_subtype_coe.comp measurable_fst)) E hE
  convert h using 1
  ext p
  constructor
  · rintro ⟨g,hg,hn,x,hx,hgx⟩
    let U : Set ℍ := {y | infDist y (closure (waistLiftSide p.1)) < p.2 ∧
      infDist (g • y) (closure (waistLiftSide p.1)) < p.2}
    have hc := continuous_infDist_pt (closure (waistLiftSide p.1))
    have hU : IsOpen U :=
      (isOpen_lt hc continuous_const).inter
        (isOpen_lt (hc.comp (isometry_smul ℍ g).continuous) continuous_const)
    obtain ⟨y,hy,hyD⟩ := hD.inter_open_nonempty U hU ⟨x,hx,hgx⟩
    exact ⟨g,hg,hn,mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hyD,hy⟩⟩⟩
  · rintro ⟨g,hg,hn,hx⟩
    obtain ⟨x,hx⟩ := mem_iUnion.mp hx
    obtain ⟨_,hx⟩ := mem_iUnion.mp hx
    exact ⟨g,hg,hn,x,hx⟩

/-- The inter-side distance in the original quotient, evaluated through
open lifts and the original deck group. Taking their closures gives the
same infimum. -/
def nativeWaistGap (p q : WaistSideRoot) : ℝ :=
  sInf {d | ∃ x ∈ waistLiftSide p, ∃ y ∈ waistLiftSide q,
    ∃ a : PSL2, a ∈ p.val.1.1.val.group ∧ dist x (a • y) = d}

theorem nativeWaistGap_lt_iff (p q : WaistSideRoot) (R : ℝ) :
    nativeWaistGap p q < R ↔ ∃ a : PSL2, a ∈ p.val.1.1.val.group ∧
      ∃ x ∈ waistLiftSide p, ∃ y ∈ waistLiftSide q, dist x (a • y) < R := by
  let D : Set ℝ := {d | ∃ x ∈ waistLiftSide p, ∃ y ∈ waistLiftSide q,
    ∃ a : PSL2, a ∈ p.val.1.1.val.group ∧ dist x (a • y) = d}
  change sInf D < R ↔ _
  constructor
  · intro h
    obtain ⟨x,hx⟩ := waistLiftSide_nonempty p
    obtain ⟨y,hy⟩ := waistLiftSide_nonempty q
    have hD : D.Nonempty := ⟨_,x,hx,y,hy,1,p.val.1.1.val.group.one_mem,rfl⟩
    obtain ⟨_,⟨x,hx,y,hy,a,ha,rfl⟩,hd⟩ := exists_lt_of_csInf_lt hD h
    exact ⟨a,ha,x,hx,y,hy,hd⟩
  · rintro ⟨a,ha,x,hx,y,hy,hd⟩
    have hB : BddBelow D := ⟨0,by rintro t ⟨x,_,y,_,a,_,rfl⟩; exact dist_nonneg⟩
    exact (csInf_le hB ⟨x,hx,y,hy,a,ha,rfl⟩).trans_lt hd

theorem measurable_nativeWaistGap : Measurable (fun p : WaistSideRoot × WaistSideRoot =>
    nativeWaistGap p.1 p.2) := by
  apply measurable_of_Iio
  intro R
  obtain ⟨D,hDc,hD⟩ := TopologicalSpace.exists_countable_dense ℍ
  let S := (WaistSideRoot × WaistSideRoot) × PSL2
  let C (x y : ℍ) : Set S := {p | x ∈ waistLiftSide p.1.1 ∧
    y ∈ waistLiftSide p.1.2 ∧ dist x (p.2 • y) < R}
  have hC (x y : ℍ) : MeasurableSet (C x y) :=
    (measurableSet_native_waist_lift.preimage (measurable_fst.fst.prodMk measurable_const)).inter
      ((measurableSet_native_waist_lift.preimage (measurable_fst.snd.prodMk measurable_const)).inter
        (measurableSet_lt (measurable_const.dist (measurable_snd.smul measurable_const)) measurable_const))
  have h := measurableSet_exists_deck (fun p : WaistSideRoot × WaistSideRoot => p.1.val.1.1)
    (measurable_fst.fst.comp (measurable_subtype_coe.comp measurable_fst))
    (⋃ x ∈ D, ⋃ y ∈ D, C x y)
    (MeasurableSet.biUnion hDc fun x _ => MeasurableSet.biUnion hDc fun y _ => hC x y)
  convert h using 1
  ext p
  change nativeWaistGap p.1 p.2 < R ↔ _
  rw [nativeWaistGap_lt_iff]
  constructor
  · rintro ⟨a,ha,x,hx,y,hy,hd⟩
    obtain ⟨x',hxD,hx',hd'⟩ := exists_dense_point_lt hD (isOpen_waistLiftSide p.1)
      (a • y) R ⟨x,hx,by rwa [dist_comm]⟩
    have hNear : dist (a⁻¹ • x') y < R := by
      rw [← (isometry_smul ℍ a).dist_eq,smul_inv_smul,dist_comm]
      exact hd'
    obtain ⟨y',hyD,hy',hd''⟩ := exists_dense_point_lt hD (isOpen_waistLiftSide p.2)
      (a⁻¹ • x') R ⟨y,hy,hNear⟩
    rw [← (isometry_smul ℍ a).dist_eq,smul_inv_smul] at hd''
    exact ⟨a,ha,mem_iUnion.mpr ⟨x',mem_iUnion.mpr ⟨hxD,mem_iUnion.mpr ⟨y',
      mem_iUnion.mpr ⟨hyD,hx',hy',hd''⟩⟩⟩⟩⟩
  · rintro ⟨a,ha,he⟩
    simp only [mem_iUnion] at he
    obtain ⟨x,_,y,_,hx,hy,hd⟩ := he
    exact ⟨a,ha,x,hx,y,hy,hd⟩

section PhysicalCut

open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCompactCore WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.BasedCarrier WP.V5.Local.AxisIntersection WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood
open scoped Pointwise

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
  [IsCancelSMul l.group ℍ]

omit [DiscreteTopology l.group] in
private theorem classDeck_translates (c : Classes.Primitive l.group) (t : ℝ) :
    (l.equivalence (classDeck l.group c) : PSL2) • (Classes.representative l.group c).axis t =
      (Classes.representative l.group c).axis (t + (Classes.representative l.group c).period) := by
  let u := Classes.representative l.group c
  rw [lift_action]
  have h := u.translates t
  rw [show u.deck = deckEquiv l.group (classDeck l.group c) from
    ((deckEquiv l.group).apply_symm_apply u.deck).symm,deckEquiv_apply] at h
  exact h

omit [DiscreteTopology l.group] in
private theorem cut_trace_eq_native_waist (c : Classes.Primitive l.group) :
    translatedAxis Γ (l.equivalence (classDeck l.group c) : PSL2) = upstairsCut l.group {c} := by
  let u := Classes.representative l.group c
  have hAxis : axisSet (l.equivalence (classDeck l.group c) : PSL2) = range u.axis :=
    axisSet_eq_range _ _ u.isometry _ u.period_pos (classDeck_translates Γ l c)
  ext x
  constructor
  · intro hx
    obtain ⟨b,y,hy,hby⟩ := mem_iUnion.mp hx
    have hδ : (l.equivalence.symm b) • y = x := by
      change (l.equivalence.symm b : SL(2,ℝ)) • y = x
      simpa only [← lift_action, MulEquiv.apply_symm_apply] using hby
    exact ⟨c,Finset.mem_singleton_self _,y,hAxis ▸ hy,
      (OrbitSurface.projection_eq_iff l.group _ _).mpr ⟨l.equivalence.symm b,hδ⟩⟩
  · rintro ⟨d,hd,y,hy,hyx⟩
    obtain rfl := Finset.mem_singleton.mp hd
    obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff l.group y x).mp hyx
    exact mem_iUnion.mpr ⟨l.equivalence b,y,hAxis.symm ▸ hy,
      (lift_action (Deck Γ) l b y).trans hb⟩

/-- Root the PSL test at the exact chamber of the original native
single-waist cut. Its element is the original primitive representative. -/
def nativeWaistSideOfCut (c : Classes.Primitive l.group) (z : ℍ)
    (hz : z ∈ cutOpen l.group {c}) : WaistSideRoot :=
  let a := l.equivalence (classDeck l.group c)
  ⟨((Γ,a.val),z),a.property,
    ⟨(Classes.representative l.group c).axis,(Classes.representative l.group c).isometry,
      (Classes.representative l.group c).period,(Classes.representative l.group c).period_pos,
      classDeck_translates Γ l c⟩,
    (cut_trace_eq_native_waist Γ l c).symm ▸ hz⟩

omit [DiscreteTopology l.group] in
theorem nativeWaistSideOfCut_lift_eq (c : Classes.Primitive l.group) (z : ℍ)
    (hz : z ∈ cutOpen l.group {c}) :
    waistLiftSide (nativeWaistSideOfCut Γ l c z hz) = cutComponent l.group {c} z := by
  change connectedComponentIn (translatedAxis Γ (l.equivalence (classDeck l.group c)))ᶜ z =
    connectedComponentIn (upstairsCut l.group {c})ᶜ z
  rw [cut_trace_eq_native_waist]

/-- The measurable PSL collision test is exactly the failure of the
original embedded exterior tube in the SL chamber. -/
theorem nativeWaistTubeCollision_iff_original (c : Classes.Primitive l.group) (z : ℍ)
    (hz : z ∈ cutOpen l.group {c}) (R : ℝ) :
    nativeWaistTubeCollision (nativeWaistSideOfCut Γ l c z hz) R ↔
      ¬ InjOn (ambientMap l.group {c} z) (coreNeighborhood l.group {c} z R) := by
  let p := nativeWaistSideOfCut Γ l c z hz
  have hC : waistLiftSide p = cutComponent l.group {c} z :=
    nativeWaistSideOfCut_lift_eq Γ l c z hz
  have hS (a : l.group) : (l.equivalence a : PSL2) ∈ waistSideStabilizer p ↔
      (a : SL(2,ℝ)) ∈ pieceGroup l.group {c} z := by
    rw [mem_pieceGroup_iff_stabilizes_component]
    have hAction : (fun x : ℍ => a • x) = fun x : ℍ => (l.equivalence a : PSL2) • x := by
      funext x
      exact (lift_action (Deck Γ) l a x).symm
    constructor
    · rintro ⟨b,hb,he⟩
      have he' : b = l.equivalence a := Subtype.ext he
      subst b
      change (fun x : ℍ => (l.equivalence a : PSL2) • x) '' waistLiftSide p =
        waistLiftSide p at hb
      rw [hAction]
      rwa [hC] at hb
    · intro ha
      refine ⟨l.equivalence a,?_,rfl⟩
      change (fun x : ℍ => (l.equivalence a : PSL2) • x) '' waistLiftSide p =
        waistLiftSide p
      rwa [hC,← hAction]
  rw [not_injOn_iff_deck_collision l.group {c} z hz R]
  have hD : closure (waistLiftSide p) = pieceDomain l.group {c} z := congrArg closure hC
  constructor
  · rintro ⟨g,hg,hg',x,hx,hgx⟩
    let b := l.equivalence.symm (⟨g,hg⟩ : Deck Γ)
    have heb : (l.equivalence b : PSL2) = g := by simp only [b,MulEquiv.apply_symm_apply]
    refine ⟨b,x,fun h => hg' (heb ▸ (hS b).mpr h),hD ▸ hx,?_⟩
    change infDist ((b : SL(2,ℝ)) • x) (pieceDomain l.group {c} z) < R
    rw [← hD,← lift_action,heb]
    exact hgx
  · rintro ⟨b,x,hb,hx,hbx⟩
    refine ⟨(l.equivalence b : PSL2),(l.equivalence b).property,fun h => hb ((hS b).mp h),
      x,hD.symm ▸ hx,?_⟩
    change infDist ((l.equivalence b : PSL2) • x) (closure (waistLiftSide p)) < R
    rw [hD,lift_action]
    exact hbx

private theorem projected_closed_gap_lt_iff {Y : Type*} [MetricSpace Y]
    (U V : Set Y) (hu : U.Nonempty) (hv : V.Nonempty) (R : ℝ) :
    sInf {r | ∃ x ∈ closure U, ∃ y ∈ closure V, dist x y = r} < R ↔
      ∃ x ∈ U, ∃ y ∈ V, dist x y < R := by
  let D : Set ℝ := {r | ∃ x ∈ closure U, ∃ y ∈ closure V, dist x y = r}
  change sInf D < R ↔ _
  constructor
  · intro hd
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hv
    have hD : D.Nonempty := ⟨_,x,subset_closure hx,y,subset_closure hy,rfl⟩
    obtain ⟨_,⟨x,hx,y,hy,rfl⟩,hxy⟩ := exists_lt_of_csInf_lt hD hd
    obtain ⟨x',hx'R,hx'U⟩ := mem_closure_iff.mp hx (ball y R) isOpen_ball (mem_ball.mpr hxy)
    obtain ⟨y',hy'R,hy'V⟩ := mem_closure_iff.mp hy (ball x' R) isOpen_ball
      (by rwa [mem_ball,dist_comm] at hx'R)
    exact ⟨x',hx'U,y',hy'V,by rwa [mem_ball,dist_comm] at hy'R⟩
  · rintro ⟨x,hx,y,hy,hxy⟩
    have hD : BddBelow D := ⟨0,by rintro r ⟨x,_,y,_,rfl⟩; exact dist_nonneg⟩
    exact (csInf_le hD ⟨x,subset_closure hx,y,subset_closure hy,rfl⟩).trans_lt hxy

/-- The measurable separation of actual pants sides is exactly the
distance of their completed cores in the original quotient metric. -/
theorem nativeWaistGap_eq_original {Y : Type*} [MetricSpace Y]
    (e : OrbitSurface l.group ≃ᵢ Y) (c d : Classes.Primitive l.group) (z w : ℍ)
    (hz : z ∈ cutOpen l.group {c}) (hw : w ∈ cutOpen l.group {d}) :
    let U := e '' ambientComponentImage l.group {c} z
    let V := e '' ambientComponentImage l.group {d} w
    nativeWaistGap (nativeWaistSideOfCut Γ l c z hz) (nativeWaistSideOfCut Γ l d w hw) =
      sInf {r | ∃ x ∈ closure U, ∃ y ∈ closure V, dist x y = r} := by
  let U := e '' ambientComponentImage l.group {c} z
  let V := e '' ambientComponentImage l.group {d} w
  let π := OrbitSurface.projection l.group
  let p := nativeWaistSideOfCut Γ l c z hz
  let q := nativeWaistSideOfCut Γ l d w hw
  change nativeWaistGap p q = _
  have hP := nativeWaistSideOfCut_lift_eq Γ l c z hz
  have hQ := nativeWaistSideOfCut_lift_eq Γ l d w hw
  have hU : U.Nonempty := ⟨e (π z),π z,⟨z,mem_cutComponent l.group {c} z hz,rfl⟩,rfl⟩
  have hV : V.Nonempty := ⟨e (π w),π w,⟨w,mem_cutComponent l.group {d} w hw,rfl⟩,rfl⟩
  have hIff (R : ℝ) : nativeWaistGap p q < R ↔
      sInf {r | ∃ x ∈ closure U, ∃ y ∈ closure V, dist x y = r} < R := by
    rw [nativeWaistGap_lt_iff,projected_closed_gap_lt_iff U V hU hV R]
    constructor
    · rintro ⟨a,ha,x,hx,y,hy,hxy⟩
      let b := l.equivalence.symm (⟨a,ha⟩ : Deck Γ)
      have he : (l.equivalence b : PSL2) = a := by simp only [b,MulEquiv.apply_symm_apply]
      have hxy' : dist (π x) (π y) ≤ dist x (a • y) := by
        calc
          _ = dist (π x) (π (b • y)) :=
            congrArg (dist (π x)) (OrbitSurface.projection_smul l.group b y).symm
          _ ≤ dist x (b • y) := OrbitSurface.dist_projection_le l.group _ _
          _ = _ := congrArg (dist x) ((lift_action (Deck Γ) l b y).symm.trans
            (congrArg (fun d : PSL2 => d • y) he))
      exact ⟨e (π x),⟨π x,⟨x,hP ▸ hx,rfl⟩,rfl⟩,
        e (π y),⟨π y,⟨y,hQ ▸ hy,rfl⟩,rfl⟩,by
          rw [e.isometry.dist_eq]
          exact hxy'.trans_lt hxy⟩
    · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨_,⟨y,hy,rfl⟩,rfl⟩,hxy⟩
      obtain ⟨b,hb⟩ := OrbitSurface.exists_dist_projection_eq l.group x y
      have hxy' : dist x ((l.equivalence b : PSL2) • y) < R := by
        rw [lift_action]
        change dist x (b • y) < R
        rw [← hb,← e.isometry.dist_eq]
        exact hxy
      exact ⟨(l.equivalence b : PSL2),(l.equivalence b).property,
        x,hP.symm ▸ hx,y,hQ.symm ▸ hy,hxy'⟩
  exact le_antisymm (le_of_not_gt (fun h => (lt_irrefl _) ((hIff _).mpr h)))
    (le_of_not_gt (fun h => (lt_irrefl _) ((hIff _).mp h)))

end PhysicalCut

section OriginalWP

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood
open WP.Geometry.HyperbolicModel

universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n : ℕ} (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0)) (S : ℝ)
  (hB : DeckRegularity (A.model g n X).surface)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "Γ" => sourceGroup (BorderedGeometry.surface (A.model g n X)) hB
local notation "Candidate" => {γ : H.Primitive g n X // γ ∈ H.shortPlanar X 2 S}
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

/-- The two quantitative Borel tests recover the original good condition
for every choice of roots in the actual original pants chambers. -/
theorem originalMovingPantsGood_iff_native
    (z : Candidate → ℍ)
    (hz : ∀ γ, z γ ∈ cutOpen l.group (originalMovingPantsCut AC X S l γ))
    (hImage : ∀ γ, sourceImage B hc l (originalMovingPantsCut AC X S l γ) (z γ) =
      (originalMovingPantsPiece AC Cuts hg X S γ).point ''
        intrinsicInterior (originalMovingPantsPiece AC Cuts hg X S γ).model)
    (R : ℝ) (γ : Candidate) :
    let c (β : Candidate) := primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X β.val)
    let p (β : Candidate) := nativeWaistSideOfCut Γ l (c β) (z β) (hz β)
    originalMovingPantsGood AC Cuts hg X S l R γ ↔
      ¬ nativeWaistTubeCollision (p γ) R ∧
        ∀ β : Candidate, γ.val ≠ β.val → 2 * R < nativeWaistGap (p γ) (p β) := by
  let c (β : Candidate) := primitiveEquiv (B).surface hc (B).curves l (A.primitiveEquiv g n X β.val)
  let p (β : Candidate) := nativeWaistSideOfCut Γ l (c β) (z β) (hz β)
  let e := CoherentLift.sourceIsometry (B).surface hc l
  let Q (β : Candidate) := originalMovingPantsPiece AC Cuts hg X S β
  have hClosed (β : Candidate) :
      closure (e '' ambientComponentImage l.group {c β} (z β)) = range (Q β).point := by
    change closure (sourceImage B hc l (originalMovingPantsCut AC X S l β) (z β)) = _
    rw [hImage β]
    unfold Q originalMovingPantsPiece
    exact (intrinsic_point_range_eq_closure_interior _ (Cuts.region _ _ _ _ _)).symm
  have hDist (β : Candidate) :
      nativeWaistGap (p γ) (p β) = originalMovingPantsGap AC Cuts hg X S γ β := by
    have h := nativeWaistGap_eq_original Γ l e (c γ) (c β) (z γ) (z β) (hz γ) (hz β)
    dsimp only at h
    rw [hClosed γ,hClosed β] at h
    exact h
  have hTube := nativeWaistTubeCollision_iff_original Γ l (c γ) (z γ) (hz γ) R
  change _ ↔ ¬ nativeWaistTubeCollision (p γ) R ∧ ∀ β, γ.val ≠ β.val → 2 * R < nativeWaistGap (p γ) (p β)
  simp only [hDist]
  constructor
  · rintro ⟨⟨z₀,hz₀,hY,hI⟩,hS⟩
    have hEq : ambientComponentImage l.group {c γ} z₀ = ambientComponentImage l.group {c γ} (z γ) :=
      (Set.image_injective.mpr e.injective) (hY.trans (hImage γ).symm)
    have hInj := coreNeighborhood_injective_of_sameImage l.group {c γ} {c γ}
      z₀ (z γ) hz₀ (hz γ) hEq R hI
    exact ⟨fun h => (hTube.mp h) hInj,hS⟩
  · rintro ⟨hI,hS⟩
    exact ⟨⟨z γ,hz γ,hImage γ,not_not.mp (fun hn => hI (hTube.mpr hn))⟩,hS⟩

end OriginalWP

end WP.V5.Stage1.LiteralCutTransplant
