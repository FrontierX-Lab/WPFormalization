import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PeriodicFibers
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Straightening two distinct simple periodic curves cannot create
additional projected intersections on the original surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BasedCarrier WP.V5.Local.ParabolicCut
open WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial Classification
open WP.Geometry.HyperbolicModel.ConvexDomain

variable {Γ : SurfaceGroup}

private theorem psl_axis_range_of_matrix_lift (a : PSLAxis Γ) (A : SL(2, ℝ))
    (hA : (QuotientGroup.mk A : PSL2) = (a.deck : PSL2)) (h : 2 < |Matrix.trace A.val|) :
    range a.axis = range (hyperbolicAxis A h) := by
  let b : PSLAxis Γ := {
    deck := a.deck
    axis := hyperbolicAxis A h
    isometry := isometry_hyperbolicAxis A h
    period := translationLength A
    period_pos := translationLength_pos A h
    translates := fun t => by
      rw [←hA]
      exact hyperbolicAxis_translates A h t
    primitive := a.primitive }
  exact pslAxis_range_eq_of_deck_eq a b rfl

set_option maxHeartbeats 1800000 in
-- Both parameter families come from the literal primitive lifts on the same plane.
/-- Distinct original geodesic traces inject into the intersection of any
pair of original simple periodic representatives of their primitive words. -/
theorem actual_geodesic_intersections_embed_in_periodic_representatives
    (a b : PSLAxis Γ) (hne : curveTrace a ≠ curveTrace b) (G H : C(ℝ,ℍ))
    (hG : ∀ t, G (t+1) = (a.deck : PSL2) • G t)
    (hH : ∀ t, H (t+1) = (b.deck : PSL2) • H t)
    (hSimpleG : InjOn (projection Γ ∘ G) (Ico 0 1))
    (hSimpleH : InjOn (projection Γ ∘ H) (Ico 0 1)) :
    Nonempty (↥(curveTrace a ∩ curveTrace b) ↪
      ↥((projection Γ '' range G) ∩ (projection Γ '' range H))) := by
  classical
  have hAxisA : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hAxisB : IsAxial (b.deck : PSL2) := ⟨b.axis,b.isometry,b.period,b.period_pos,b.translates⟩
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a.deck : PSL2)
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective (b.deck : PSL2)
  have hHypA := (isAxial_mk_iff A).mp (hA.symm ▸ hAxisA)
  have hHypB := (isAxial_mk_iff B).mp (hB.symm ▸ hAxisB)
  have hRangeA := psl_axis_range_of_matrix_lift a A hA hHypA
  have hRangeB := psl_axis_range_of_matrix_lift b B hB hHypB
  have hDistinct (d : Deck Γ) :
      range a.axis ≠ (fun z : ℍ => (d : PSL2) • z) '' range b.axis := by
    intro he
    apply hne
    change projection Γ '' range a.axis = projection Γ '' range b.axis
    rw [he,image_image]
    exact image_congr (fun z _ => projection_smul Γ d z)
  let S := ↥(curveTrace a ∩ curveTrace b)
  have hLift (p : S) : ∃ (x y : ℝ) (d : Deck Γ),
      projection Γ (a.axis x) = p.val ∧ a.axis x = (d : PSL2) • b.axis y := by
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := p.property.1
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := p.property.2
    obtain ⟨d,hd⟩ := (projection_eq_iff Γ (b.axis y) (a.axis x)).mp (hy.trans hx.symm)
    exact ⟨x,y,d,hx,hd.symm⟩
  choose x y d hx hMeet using hLift
  have hTop (p : S) : ∃ u v : ℝ, G u = (d p : PSL2) • H v := by
    obtain ⟨F,hF⟩ := QuotientGroup.mk_surjective (d p : PSL2)
    have hAct (q : ℍ) : F • q = (d p : PSL2) • q := by
      change (QuotientGroup.mk F : PSL2) • q = _
      rw [hF]
    by_contra! hNo
    have hDis : Disjoint (range G) ((fun z : ℍ => F • z) '' range H) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨u,rfl⟩ ⟨_,⟨v,rfl⟩,hUV⟩
      exact hNo u v (hUV.symm.trans (hAct _))
    have hD : range (hyperbolicAxis A hHypA) ≠
        (fun z : ℍ => F • z) '' range (hyperbolicAxis B hHypB) := by
      rw [←hRangeA,←hRangeB,funext hAct]
      exact hDistinct (d p)
    have hDis' := original_periodic_disjoint_straightened_axes A B F hHypA hHypB G H
      (fun t => (hG t).trans (by change _ = (QuotientGroup.mk A : PSL2) • G t; rw [hA]))
      (fun t => (hH t).trans (by change _ = (QuotientGroup.mk B : PSL2) • H t; rw [hB])) hDis hD
    rw [←hRangeA,←hRangeB] at hDis'
    exact Set.disjoint_left.mp hDis' (mem_range_self (x p))
      ⟨b.axis (y p),mem_range_self _,(hAct _).trans (hMeet p).symm⟩
  choose u v hTopMeet using hTop
  let q (p : S) := projection Γ (G (u p))
  have hQH (p : S) : projection Γ (H (v p)) = q p := by
    change _ = projection Γ (G (u p))
    rw [hTopMeet]
    exact (projection_smul Γ (d p) (H (v p))).symm
  have hPerG (t : ℝ) : (projection Γ ∘ G) (t+1) = (projection Γ ∘ G) t := by
    change projection Γ (G (t+1)) = projection Γ (G t)
    rw [hG]
    exact projection_smul Γ a.deck (G t)
  have hPerH (t : ℝ) : (projection Γ ∘ H) (t+1) = (projection Γ ∘ H) t := by
    change projection Γ (H (t+1)) = projection Γ (H t)
    rw [hH]
    exact projection_smul Γ b.deck (H t)
  refine ⟨{
    toFun := fun p => ⟨q p,mem_image_of_mem _ (mem_range_self (u p)),⟨H (v p),mem_range_self _,hQH p⟩⟩
    inj' := ?_ }⟩
  intro p r hpr
  have hQ : q p = q r := congrArg Subtype.val hpr
  obtain ⟨n,hn⟩ := (periodic_eq_iff one_pos hPerG hSimpleG (u p) (u r)).mp hQ
  obtain ⟨m,hm⟩ := (periodic_eq_iff one_pos hPerH hSimpleH (v p) (v r)).mp
    ((hQH p).trans (hQ.trans (hQH r).symm))
  have hGE := (psl_zpow_smul_axis (a.deck : PSL2) G 1 (fun t => (hG t).symm) n (u p)).trans (congrArg G hn).symm
  have hHE := (psl_zpow_smul_axis (b.deck : PSL2) H 1 (fun t => (hH t).symm) m (v p)).trans (congrArg H hm).symm
  have hDeck : a.deck^n * d p = d r * b.deck^m := by
    letI : IsCancelSMul (Deck Γ) ℍ :=
      WP.V5.Stage1.CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
    apply IsCancelSMul.right_cancel (a.deck^n * d p) (d r * b.deck^m) (H (v p))
    change (a.deck^n * d p : Deck Γ) • H (v p) = (d r * b.deck^m : Deck Γ) • H (v p)
    rw [mul_smul,mul_smul]
    change (a.deck : PSL2)^n • ((d p : PSL2) • H (v p)) =
      (d r : PSL2) • ((b.deck : PSL2)^m • H (v p))
    rw [←hTopMeet p,hGE,hHE,hTopMeet r]
  have hDeck' : a.deck^(-n) * d r = d p * b.deck^(-m) := by
    simp only [zpow_neg]
    calc
      _ = (a.deck^n)⁻¹ * (d r * b.deck^m) * (b.deck^m)⁻¹ := by group
      _ = _ := by rw [←hDeck]; group
  have hAR := psl_zpow_smul_axis (a.deck : PSL2) a.axis a.period a.translates (-n) (x r)
  have hBR := psl_zpow_smul_axis (b.deck : PSL2) b.axis b.period b.translates (-m) (y r)
  let z := a.axis (x r + (-n : ℤ) * a.period)
  have hZ : z = (d p : PSL2) • b.axis (y r + (-m : ℤ) * b.period) := by
    dsimp only [z]
    rw [←hAR,hMeet r,←mul_smul,←hBR,←mul_smul]
    exact congrArg (fun e : Deck Γ => (e : PSL2) • b.axis (y r)) hDeck'
  have hEq : z = a.axis (x p) := by
    by_contra hZNE
    apply hDistinct (d p)
    have hL := line_range_eq_of_two_points a.axis ((d p : PSL2) • b.axis) a.isometry
      ((isometry_smul ℍ (d p : PSL2)).comp b.isometry) hZNE
      (show z ∈ range a.axis from mem_range_self _)
      (mem_range_self (x p))
      ⟨y r + (-m : ℤ)*b.period,hZ.symm⟩ ⟨y p,(hMeet p).symm⟩
    have hL' : range a.axis = range ((fun z : ℍ => (d p : PSL2) • z) ∘ b.axis) := hL
    exact hL'.trans (range_comp _ _)
  apply Subtype.ext
  have hProj : projection Γ z = r.val := by
    dsimp only [z]
    rw [←hAR,←Subgroup.coe_zpow]
    exact (projection_smul Γ (a.deck^(-n)) (a.axis (x r))).trans (hx r)
  rw [←hProj,hEq,hx]

/-- The original target geodesic lifts hit by one written period of the
first loop, with only the terminal endpoint included. -/
def actualLiftLinesMeetingLoopPeriod (b : PSLAxis Γ) (G : C(ℝ,ℍ)) (u₀ : ℝ) : Set (Set ℍ) :=
  {L | ∃ d : Deck Γ, L = (fun z : ℍ => (d : PSL2) • z) '' range b.axis ∧
    (L ∩ G '' Ioc u₀ (u₀+1)).Nonempty}

set_option maxHeartbeats 2000000 in
-- The original target lift is tracked through the exact integer period shift.
/-- Each projected straightened crossing determines a different target
lift meeting the chosen fundamental path piece. The path may share entire
subarcs with the target, all of which contribute at most one hit per lift. -/
theorem actual_geodesic_intersections_embed_in_period_lift_lines
    (a b : PSLAxis Γ) (hne : curveTrace a ≠ curveTrace b) (G : C(ℝ,ℍ))
    (hG : ∀ t, G (t+1) = (a.deck : PSL2) • G t) (u₀ : ℝ) :
    Nonempty (↥(curveTrace a ∩ curveTrace b) ↪ ↥(actualLiftLinesMeetingLoopPeriod b G u₀)) := by
  classical
  have hAxisA : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hAxisB : IsAxial (b.deck : PSL2) := ⟨b.axis,b.isometry,b.period,b.period_pos,b.translates⟩
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a.deck : PSL2)
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective (b.deck : PSL2)
  have hHypA := (isAxial_mk_iff A).mp (hA.symm ▸ hAxisA)
  have hHypB := (isAxial_mk_iff B).mp (hB.symm ▸ hAxisB)
  have hRangeA := psl_axis_range_of_matrix_lift a A hA hHypA
  have hRangeB := psl_axis_range_of_matrix_lift b B hB hHypB
  let H : C(ℝ,ℍ) := ⟨fun v => b.axis (v*b.period),b.isometry.continuous.comp
    (continuous_id.mul continuous_const)⟩
  have hH (v : ℝ) : H (v+1) = (QuotientGroup.mk B : PSL2) • H v := by
    rw [hB]
    change b.axis ((v+1)*b.period) = (b.deck : PSL2) • b.axis (v*b.period)
    rw [add_mul,one_mul,←b.translates]
  have hHRange : range H = range b.axis := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact mem_range_self (v*b.period)
    · rintro ⟨v,rfl⟩
      refine ⟨v/b.period,?_⟩
      change b.axis (v/b.period*b.period) = b.axis v
      rw [div_mul_cancel₀ _ b.period_pos.ne']
  let L (d : Deck Γ) := (fun z : ℍ => (d : PSL2) • z) '' range b.axis
  have hDistinct (d : Deck Γ) : range a.axis ≠ L d := by
    intro he
    apply hne
    change projection Γ '' range a.axis = projection Γ '' range b.axis
    rw [he,image_image]
    exact image_congr (fun z _ => projection_smul Γ d z)
  let S := ↥(curveTrace a ∩ curveTrace b)
  have hMatch (p : S) : ∃ (d : Deck Γ) (x : ℝ),
      projection Γ (a.axis x) = p.val ∧ a.axis x ∈ L d ∧
      (L d ∩ G '' Ioc u₀ (u₀+1)).Nonempty := by
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := p.property.1
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := p.property.2
    obtain ⟨d,hd⟩ := (projection_eq_iff Γ (b.axis y) (a.axis x)).mp (hy.trans hx.symm)
    obtain ⟨D,hD⟩ := QuotientGroup.mk_surjective (d : PSL2)
    have hAct (q : ℍ) : D • q = (d : PSL2) • q := by
      change (QuotientGroup.mk D : PSL2) • q = _
      rw [hD]
    have hTop : ∃ u v : ℝ, G u = (d : PSL2) • b.axis v := by
      by_contra! hNo
      have hDis : Disjoint (range G) ((fun z : ℍ => D • z) '' range H) := by
        apply Set.disjoint_left.mpr
        rintro _ ⟨u,rfl⟩ ⟨z,hz,he⟩
        obtain ⟨v,hv⟩ := hHRange ▸ hz
        exact hNo u v (he.symm.trans ((hAct z).trans (congrArg (fun q => (d : PSL2) • q) hv.symm)))
      have hD' : range (hyperbolicAxis A hHypA) ≠
          (fun z : ℍ => D • z) '' range (hyperbolicAxis B hHypB) := by
        rw [←hRangeA,←hRangeB,funext hAct]
        exact hDistinct d
      have hDis' := original_periodic_disjoint_straightened_axes A B D hHypA hHypB G H
        (fun t => (hG t).trans (by
          change _ = (QuotientGroup.mk A : PSL2) • G t
          rw [hA])) hH hDis hD'
      rw [←hRangeA,←hRangeB] at hDis'
      exact Set.disjoint_left.mp hDis' (mem_range_self x)
        ⟨b.axis y,mem_range_self _,(hAct _).trans hd⟩
    obtain ⟨w,v,hw⟩ := hTop
    let u := toIocMod one_pos u₀ w
    let k := toIocDiv one_pos u₀ w
    have hu : u ∈ Ioc u₀ (u₀+1) := toIocMod_mem_Ioc one_pos u₀ w
    have hk : w = u + (k : ℝ)*1 := by
      have h := self_sub_toIocMod one_pos u₀ w
      change w-u = k • (1 : ℝ) at h
      rw [zsmul_eq_mul] at h
      linarith
    have hGPeriod : (a.deck : PSL2)^k • G u = G w :=
      (psl_zpow_smul_axis (a.deck : PSL2) G 1 (fun t => (hG t).symm) k u).trans
        (congrArg G hk.symm)
    let d' := a.deck^(-k)*d
    have hG' : G u = (d' : PSL2) • b.axis v := by
      change G u = ((a.deck : PSL2)^(-k) * (d : PSL2)) • b.axis v
      rw [mul_smul,←hw,←hGPeriod,zpow_neg,inv_smul_smul]
    let x' := x + (-k : ℤ)*a.period
    have hX : (a.deck : PSL2)^(-k) • a.axis x = a.axis x' :=
      psl_zpow_smul_axis (a.deck : PSL2) a.axis a.period a.translates (-k) x
    have hx' : projection Γ (a.axis x') = p.val := by
      rw [←hX,←Subgroup.coe_zpow]
      exact (projection_smul Γ (a.deck^(-k)) (a.axis x)).trans hx
    have hL : a.axis x' ∈ L d' := by
      refine ⟨b.axis y,mem_range_self _,?_⟩
      change ((a.deck : PSL2)^(-k) * (d : PSL2)) • b.axis y = a.axis x'
      have hd' : (d : PSL2) • b.axis y = a.axis x := hd
      rw [mul_smul,hd',hX]
    exact ⟨d',x',hx',hL,G u,⟨b.axis v,mem_range_self _,hG'.symm⟩,⟨u,hu,rfl⟩⟩
  choose d x hπ hX hMeet using hMatch
  refine ⟨⟨fun p => ⟨L (d p),d p,rfl,hMeet p⟩,?_⟩⟩
  intro p q hpq
  have hL : L (d p) = L (d q) := congrArg Subtype.val hpq
  have hEq : a.axis (x p) = a.axis (x q) := by
    by_contra hEq
    apply hDistinct (d p)
    let B' := (d p : PSL2) • b.axis
    have hB' : range B' = L (d p) := by
      change range ((fun z : ℍ => (d p : PSL2) • z) ∘ b.axis) = _
      exact range_comp _ _
    have h := line_range_eq_of_two_points a.axis B' a.isometry
      ((isometry_smul ℍ (d p : PSL2)).comp b.isometry) hEq (mem_range_self _) (mem_range_self _)
      (hB'.symm ▸ hX p) (hB'.symm ▸ hL.symm ▸ hX q)
    exact h.trans hB'
  exact Subtype.ext ((hπ p).symm.trans ((congrArg (projection Γ) hEq).trans (hπ q)))

end WP.V5.BoundaryRelabelProposal
