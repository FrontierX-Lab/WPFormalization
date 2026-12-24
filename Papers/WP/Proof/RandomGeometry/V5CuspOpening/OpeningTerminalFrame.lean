import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningDisjointTwists
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningTerminalChart
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningTerminalStabilizers
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningForwardCriterion
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceCuffTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceFamily

/-! A based terminal frame shared by the old cusped marking and its
physical positive opening makes all single-cuff twists equivariant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead WP.V5.CuspOpening

set_option maxHeartbeats 1500000 in
-- Simultaneous based identifications are needed for every nonroot word.
/-- Every geometric marking has a genuine terminal reference cut,
and its opposite stabilizer maps onto precisely the entire nonroot subgroup. -/
theorem opening_marked_terminal_data {R : CofiniteSurfaceGroup} {s : Shape}
    {P : PeripheralSystem R.val (s.numLeaves + 2)}
    (D : ReferencePants R P 0)
    (x : Coordinates s) (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (X : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (hN : 2 ≤ s.numLeaves)
    (ρ : MarkedRepresentation P)
    (E : Deck R.val ≃* Deck (openingOldReference X.val).val)
    (hE : ∀ d, ρ.val.hom d = (E d : PSL2)) :
    ∃ (B : ReferencePants R P 0) (j : Fin (pantsDimension 0 (s.numLeaves + 2)))
      (r : Deck R.val) (H : FN.CutComponent (B.axis j)),
      OpeningTerminalCut B j r H ∧
      E r = actualFiniteShapeWordEquiv x X.val (FreeGroup.of (.inl ())) ∧
      E (B.axis j).deck = actualFiniteShapeWordEquiv x X.val (actualFiniteShapeTerminalWord s) ∧
      ∀ d, d ∈ FN.componentStabilizer (B.axis j) H ↔ E d ∈ openingNonrootSubgroup x X.val := by
  let e := actualFiniteShapeWordEquiv x X.val
  let W := e.trans E.symm
  let r := W (FreeGroup.of (.inl ()))
  have hr : E r = e (FreeGroup.of (.inl ())) := E.apply_symm_apply _
  obtain ⟨a,ha,_,hS⟩ := opening_simple_terminal_axis x hx X hN
  let j : Fin (pantsDimension 0 (s.numLeaves + 2)) := ⟨0,by unfold pantsDimension; omega⟩
  obtain ⟨B,hB⟩ := opening_reference_adapt_simple_axis D j ρ E hE a hS
  have he : E (B.axis j).deck = e (actualFiniteShapeTerminalWord s) := hB.trans ha
  have hp (i : LeafIndex s) : IsParabolicPSL (W (FreeGroup.of i) : PSL2) := by
    apply (ρ.property.typePreserving _).mp
    rw [hE]
    change IsParabolicPSL (E (E.symm (e (FreeGroup.of i))) : PSL2)
    rw [E.apply_symm_apply]
    obtain ⟨p,hp⟩ := actual_finite_terminal_word_is_peripheral x hx X i
    rw [show e (FreeGroup.of i) = _ from hp]
    exact X.val.cusps.peripheral.parabolic p
  have hSep := separating_presentation_of_marked_parabolic_basis (B.sides j)
    (B.simple j) (B.presentation j) W hp
  obtain ⟨b,U,ε,hb,hb',hL,hR,_⟩ :=
    exists_actual_finite_wp_marked_single_cuff_transport_with_presentation ρ E hE
      (B.axis j) (B.sides j) (B.simple j)
  have hSide := opening_terminal_stabilizers x hx X hN b (hb.trans he) hb' U
  have hRoot : E r ∈ openingRootSubgroup x X.val := by
    rw [hr]
    exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (mem_singleton _))
  have hChoose : ∃ H : FN.CutComponent (B.axis j),
      ((H = (B.sides j).left ∧ r ∈ FN.componentStabilizer (B.axis j) (B.sides j).right) ∨
       (H = (B.sides j).right ∧ r ∈ FN.componentStabilizer (B.axis j) (B.sides j).left)) ∧
      ∀ d, d ∈ FN.componentStabilizer (B.axis j) H ↔ E d ∈ openingNonrootSubgroup x X.val := by
    cases ε <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hL hR
    · rcases hSide with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · rw [hu] at hL
        rw [hv] at hR
        exact ⟨_,Or.inl ⟨rfl,(hR _).mpr hRoot⟩,hL⟩
      · rw [hu] at hR
        rw [hv] at hL
        exact ⟨_,Or.inr ⟨rfl,(hL _).mpr hRoot⟩,hR⟩
    · rcases hSide with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · rw [hu] at hR
        rw [hv] at hL
        exact ⟨_,Or.inr ⟨rfl,(hL _).mpr hRoot⟩,hR⟩
      · rw [hu] at hL
        rw [hv] at hR
        exact ⟨_,Or.inl ⟨rfl,(hR _).mpr hRoot⟩,hL⟩
  obtain ⟨H,hH,hH'⟩ := hChoose
  refine ⟨B,j,r,H,?_,hr,he,hH'⟩
  let k := Fin.last (s.numLeaves + 1)
  have hPeriod : E ((B.axis j).deck * r) = (X.val.cusps.peripheral.generator k)⁻¹ := by
    rw [map_mul,he,hr,←map_mul]
    exact actual_finite_terminal_period_is_marked_origin_inv x hx X
  refine ⟨hSep,hH,?_,hp (.inl ()),?_,?_,?_⟩
  · intro hn
    obtain ⟨p,hp⟩ := actual_finite_terminal_word_is_peripheral x hx X (.inl ())
    apply (X.val.cusps.peripheral.primitive p).1
    rw [←hp,←hr,hn,map_one]
  · intro hn
    apply (X.val.cusps.peripheral.primitive k).1
    rwa [hn,map_one,eq_comm,inv_eq_one] at hPeriod
  · change IsParabolicPSL ((((B.axis j).deck * r : Deck R.val)⁻¹ : Deck R.val) : PSL2)
    apply (ρ.property.typePreserving _).mp
    rw [hE,map_inv,hPeriod,inv_inv]
    exact X.val.cusps.peripheral.parabolic k
  · intro M hM hrM
    apply top_unique
    intro d hd
    clear hd
    obtain ⟨w,rfl⟩ := W.surjective d
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact M.one_mem
    | of i =>
      rcases i with ⟨⟩ | i
      · exact hrM
      · apply hM
        apply (hH' _).mpr
        change E (E.symm (e _)) ∈ _
        rw [E.apply_symm_apply]
        refine ⟨FreeGroup.of i,?_⟩
        change e (FreeGroup.map Sum.inr _) = _
        rw [FreeGroup.map.of]
    | inv_of i hi => rw [map_inv]; exact M.inv_mem hi
    | mul u v hu hv => rw [map_mul]; exact M.mul_mem hu hv

open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open SideDevelopment OriginLevelDictionary

private theorem terminal_projective_conjugation (A B C : SL(2, ℝ))
    (hB : 0 < Matrix.trace B.val) (hC : 0 < Matrix.trace C.val)
    (h : project A * project B * (project A)⁻¹ = project C) : A * B = C * A := by
  rw [← map_inv,← map_mul,← map_mul] at h
  rcases sl2_eq_or_eq_neg_of_projective_eq _ _ h with e | e
  · rw [e]
    group
  · rw [e,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,trace_conjugate] at hC
    linarith

private theorem opening_forward_root_frame {t u : ℝ} (ht : 0 < t)
    (a : PSL2) (hA : a * project leafTranslationSL * a⁻¹ = project leafTranslationSL)
    (hU : a * project (actualFiniteWPLowerUnipotent t) * a⁻¹ =
      project (actualFiniteWPLowerUnipotent u)) (d : ℝ) :
    a * project (openingMatrix d) * a⁻¹ = project (openingMatrix d) := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  have hd : 0 < Matrix.trace leafTranslationSL.val := by
    norm_num [leafTranslationSL,Matrix.trace_fin_two]
  have hL (r : ℝ) : 0 < Matrix.trace (actualFiniteWPLowerUnipotent r).val := by
    norm_num [actualFiniteWPLowerUnipotent,Matrix.trace_fin_two]
  have hK := terminal_projective_conjugation A _ _ hd hd hA
  have hQ := terminal_projective_conjugation A _ _ (hL t) (hL u) hU
  have hab : A 0 1 = 0 := by
    have h0 := congrArg (fun M : SL(2, ℝ) => M 0 0) hQ
    by_contra hn
    simp [actualFiniteWPLowerUnipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two,hn,ht.ne'] at h0
  have hac : A 1 0 = 0 := by
    have h1 := congrArg (fun M : SL(2, ℝ) => M 0 0) hK
    simp [leafTranslationSL,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two] at h1
    linarith
  have h2 : A 0 0 = A 1 1 := by
    have h := congrArg (fun M : SL(2, ℝ) => M 0 1) hK
    simpa [leafTranslationSL,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hab] using h
  have hSame : A * openingMatrix d = openingMatrix d * A := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [openingMatrix,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
        Fin.sum_univ_two,hab,hac,h2,mul_comm]
  change project A * _ * (project A)⁻¹ = _
  rw [← map_mul,hSame,map_mul,mul_inv_cancel_right]

private theorem terminal_cusped_conjugate {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} (ρ τ : MarkedRepresentation P)
    (h : toMarkedClass ρ = toMarkedClass τ) : RepresentationConjugate ρ.val τ.val := by
  let rel (a b : MarkedRepresentation P) := RepresentationConjugate a.val b.val
  have hEquiv : Equivalence rel := by
    refine ⟨fun a => ⟨1,fun _ => by simp⟩,?_,?_⟩
    · rintro a b ⟨c,hc⟩
      refine ⟨c⁻¹,fun d => ?_⟩
      rw [hc d]
      group
    · rintro a b c ⟨u,hu⟩ ⟨v,hv⟩
      refine ⟨u*v,fun d => ?_⟩
      rw [hv d,hu d]
      group
  exact hEquiv.eqvGen_iff.mp (Quot.eqvGen_exact h)

section Matching

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (D : ReferencePants R P 0) (j : Fin (pantsDimension 0 n)) (r : Deck R.val)
  (H : FN.CutComponent (D.axis j)) {L : Fin n → ℝ} (d : ℝ)

/-- The simultaneous old cusp and mixed representations in the physical
root frame of one actual strict shape. -/
def OpeningTerminalFrame (ρ : MarkedRepresentation P)
    (σ : BorderedWP.MarkedRepresentation P L) : Prop :=
  (∀ a ∈ FN.componentStabilizer (D.axis j) H, ρ.val.hom a = σ.val.hom a) ∧
  ρ.val.hom r = project leafTranslationSL ∧ σ.val.hom r = project (openingMatrix d) ∧
  ∃ t : ℝ, 0 < t ∧
    ρ.val.hom ((D.axis j).deck * r) = project (actualFiniteWPLowerUnipotent t)

set_option maxHeartbeats 1300000 in
-- Simultaneous calibrations use the real based terminal and root holonomies.
/-- Directly on the original marked spaces, every equality expressing
a one-cuff physical shift in the cusped chart implies the same physical
shift in the mixed chart. -/
theorem opening_terminal_twist_chart (h : OpeningTerminalCut D j r H)
    (ρ ρ' : MarkedRepresentation P) (σ σ' : BorderedWP.MarkedRepresentation P L)
    (hx : OpeningTerminalFrame D j r H d ρ σ) (hy : OpeningTerminalFrame D j r H d ρ' σ')
    (F : FN.ClassicalFNCoordinates D) (G : BorderedWP.ClassicalFNCoordinates D L)
    (i : Fin (pantsDimension 0 n)) (t : ℝ)
    (hF : (F.chart (toMarkedClass ρ')).val =
      ((F.chart (toMarkedClass ρ)).val.1,
        fun u => (F.chart (toMarkedClass ρ)).val.2 u + if u = i then t else 0)) :
    (G.chart (BorderedWP.toMarkedClass σ')).val =
      ((G.chart (BorderedWP.toMarkedClass σ)).val.1,
        fun u => (G.chart (BorderedWP.toMarkedClass σ)).val.2 u + if u = i then t else 0) := by
  obtain ⟨τ,hτ,_⟩ := F.physicalTwists ρ i t
  obtain ⟨υ,hυ,_⟩ := G.physicalTwists σ i t
  have hc : toMarkedClass ρ' = toMarkedClass τ :=
    F.chart.injective (Subtype.ext (hF.trans (F.actualTwist ρ τ i t hτ).symm))
  obtain ⟨c,hc⟩ := terminal_cusped_conjugate ρ' τ hc
  obtain ⟨k,l,hr,hs,hq,hH⟩ := opening_terminal_all_twists D j r H h ρ τ σ υ hx.1 i t hτ hυ
  let a := k*c⁻¹
  have he (w : Deck R.val) : k * τ.val.hom w * k⁻¹ = a * ρ'.val.hom w * a⁻¹ := by
    rw [hc]
    unfold a
    group
  rw [he] at hr hq
  have hT : a * project leafTranslationSL * a⁻¹ = project leafTranslationSL := by
    rwa [hy.2.1,hx.2.1] at hr
  obtain ⟨s,hs',hsy⟩ := hy.2.2.2
  obtain ⟨u,_,hux⟩ := hx.2.2.2
  have hU : a * project (actualFiniteWPLowerUnipotent s) * a⁻¹ =
      project (actualFiniteWPLowerUnipotent u) := by
    rw [←hsy,←hux,map_mul,map_mul,←hq,←hr]
    group
  let f := (MulAut.conj a).toMonoidHom.comp σ'.val.hom
  let g := (MulAut.conj l).toMonoidHom.comp υ.val.hom
  have hAll : f.eqLocus g = ⊤ := by
    apply h.2.2.2.2.2.2
    · intro w hw
      change a * σ'.val.hom w * a⁻¹ = l * υ.val.hom w * l⁻¹
      rw [←hy.1 w hw,←he,hH w hw]
    · change a * σ'.val.hom r * a⁻¹ = l * υ.val.hom r * l⁻¹
      rw [hs,hy.2.2.1,hx.2.2.1]
      exact opening_forward_root_frame hs' a hT hU d
  have hcl : BorderedWP.toMarkedClass σ' = BorderedWP.toMarkedClass υ := by
    apply Quot.sound
    refine ⟨a⁻¹*l,fun w => ?_⟩
    have hh : w ∈ f.eqLocus g := by rw [hAll]; exact Subgroup.mem_top _
    change a * σ'.val.hom w * a⁻¹ = l * υ.val.hom w * l⁻¹ at hh
    calc
      _ = l⁻¹ * (l * υ.val.hom w * l⁻¹) * l := by group
      _ = _ := by rw [←hh]; group
  rw [hcl]
  exact G.actualTwist σ υ i t hυ

end Matching

/-- The measured source markings at each strict shape and the actual
positive representatives have precisely the required root frame. -/
theorem opening_marked_frame_of_words {R : CofiniteSurfaceGroup} {s : Shape}
    {P : PeripheralSystem R.val (s.numLeaves + 2)}
    (D : ReferencePants R P 0) (j : Fin (pantsDimension 0 (s.numLeaves + 2)))
    (r : Deck R.val) (H : FN.CutComponent (D.axis j)) {L : Fin (s.numLeaves + 2) → ℝ}
    (x : Coordinates s) (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (X : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (hN : 2 ≤ s.numLeaves)
    (ρ : MarkedRepresentation P) (σ : BorderedWP.MarkedRepresentation P L)
    (E : Deck R.val ≃* Deck (openingOldReference X.val).val)
    (hr : E r = actualFiniteShapeWordEquiv x X.val (FreeGroup.of (.inl ())))
    (hq : E (D.axis j).deck = actualFiniteShapeWordEquiv x X.val (actualFiniteShapeTerminalWord s))
    (hH : ∀ a, a ∈ FN.componentStabilizer (D.axis j) H ↔ E a ∈ openingNonrootSubgroup x X.val)
    {d : ℝ} (hd : 0 ≤ d)
    (hρ : ∀ a, ρ.val.hom a = (E a : PSL2))
    (hσ : ∀ a, σ.val.hom a = (openingFoldRepresentation X.val d hd).hom (E a)) :
    OpeningTerminalFrame D j r H d ρ σ := by
  let e := actualFiniteShapeWordEquiv x X.val
  have hT : ρ.val.hom r = project leafTranslationSL := by
    rw [hρ,hr,←actual_finite_shape_relative_word_projects s x hx X.val]
    rw [actual_finite_shape_relative_root_sl]
  refine ⟨fun a ha => ?_,hT,?_,?_⟩
  · rw [hρ,hσ]
    obtain ⟨w,hw⟩ := (hH a).mp ha
    rw [←hw]
    exact (opening_nonroot_word_fixed x X.val d hd w).symm
  · rw [hσ,hr]
    let i : LeafIndex s := .inl ()
    let v := actualLeafIndexEquiv ⟨s, x⟩ i
    have he : openingFoldHom X.val.geometry.atlas 0 (FreeGroup.of v) =
        (actualFiniteShapeWordEquiv x X.val (FreeGroup.of i) : PSL2) := by
      rw [actual_finite_shape_word_equiv_leaf,openingFoldHom,FreeGroup.lift_apply_of,
        openingFoldGenerator_zero]
      rfl
    have hh := opening_marking_on_word X.val.geometry.atlas X.val.geometry.holonomy d hd _ _ he
    rw [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator,
      ite_eq_left (show v.val = rootVertex _ from rfl)] at hh
    exact hh
  · let Q := finiteOriginRawRootFrameSL ⟨⟨s, x⟩, hx⟩
    let t := finiteOriginScale ⟨s, x⟩ * Q 1 0 ^ 2
    obtain ⟨ht,hWidth⟩ := opening_ordered_terminal_width x hx X hN
    change 4 < t at ht
    have he : (e (actualFiniteShapeTerminalWord s) : PSL2) =
        project (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹) :=
      (opening_ordered_terminal_fixed x X.val 0 le_rfl).symm.trans (hWidth 0 le_rfl)
    refine ⟨t,by linarith,?_⟩
    rw [map_mul,hT,hρ,hq,he,←map_mul,inv_mul_cancel_right]

/-- Every realization of one strict shape gives the same based old
representation after the common shape change. -/
theorem opening_common_old_shape {s : Shape} (x y : Coordinates s)
    (hy : StrictAdmissible 0 s y) (R : FiniteRealization ⟨s, x⟩)
    (S T : FiniteRealization ⟨s, y⟩) (d : Deck (openingOldReference R).val) :
    (actualFiniteCommonShapeRepresentation x y R T).hom d =
      (actualFiniteCommonShapeDeckChange x y R S d : PSL2) := by
  obtain ⟨w,rfl⟩ := (actualFiniteShapeWordEquiv x R).surjective d
  change _ = (actualFiniteCommonShapeRepresentation x y R S).hom _
  rw [actual_finite_common_shape_representation_word,actual_finite_common_shape_representation_word,
    ←actual_finite_shape_relative_word_projects s y hy T,
    ←actual_finite_shape_relative_word_projects s y hy S]

/-- The nonroot subgroup, the terminal word and the root generator
are simultaneously carried by each labelled common-shape change. -/
theorem opening_marked_cut_change {R : CofiniteSurfaceGroup} {s : Shape}
    {P : PeripheralSystem R.val (s.numLeaves + 2)}
    (D : ReferencePants R P 0) (j : Fin (pantsDimension 0 (s.numLeaves + 2)))
    (r : Deck R.val) (H : FN.CutComponent (D.axis j))
    (x y : Coordinates s) (X : FiniteRealization ⟨s, x⟩) (Y : FiniteRealization ⟨s, y⟩)
    (E : Deck R.val ≃* Deck (openingOldReference X).val)
    (hr : E r = actualFiniteShapeWordEquiv x X (FreeGroup.of (.inl ())))
    (hq : E (D.axis j).deck = actualFiniteShapeWordEquiv x X (actualFiniteShapeTerminalWord s))
    (hH : ∀ a, a ∈ FN.componentStabilizer (D.axis j) H ↔ E a ∈ openingNonrootSubgroup x X) :
    let K := E.trans (actualFiniteCommonShapeDeckChange x y X Y)
    K r = actualFiniteShapeWordEquiv y Y (FreeGroup.of (.inl ())) ∧
    K (D.axis j).deck = actualFiniteShapeWordEquiv y Y (actualFiniteShapeTerminalWord s) ∧
    ∀ a, a ∈ FN.componentStabilizer (D.axis j) H ↔ K a ∈ openingNonrootSubgroup y Y := by
  intro K
  refine ⟨?_,?_,?_⟩
  · simp only [K,MulEquiv.trans_apply,hr,actualFiniteCommonShapeDeckChange,
      MulEquiv.symm_apply_apply]
  · simp only [K,MulEquiv.trans_apply,hq,actualFiniteCommonShapeDeckChange,
      MulEquiv.symm_apply_apply]
  · intro a
    rw [hH]
    constructor
    · rintro ⟨w,hw⟩
      refine ⟨w,?_⟩
      change actualFiniteShapeWordEquiv x X (FreeGroup.map Sum.inr w) = E a at hw
      simp only [K,MulEquiv.trans_apply,←hw,actualFiniteCommonShapeDeckChange,
        MulEquiv.symm_apply_apply]
      rfl
    · rintro ⟨w,hw⟩
      refine ⟨w,?_⟩
      apply (actualFiniteCommonShapeDeckChange x y X Y).injective
      change actualFiniteShapeWordEquiv y Y (FreeGroup.map Sum.inr w) = K a at hw
      rw [show actualFiniteCommonShapeDeckChange x y X Y (E a) = K a from rfl,←hw]
      change actualFiniteCommonShapeDeckChange x y X Y
        (actualFiniteShapeWordEquiv x X (FreeGroup.map Sum.inr w)) = _
      simp only [actualFiniteCommonShapeDeckChange,MulEquiv.trans_apply,MulEquiv.symm_apply_apply]

end WP.V5.Brownian.BC.FiniteForestGeometry
