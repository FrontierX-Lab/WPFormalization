import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualWaistNeighborhood
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveWedgeProjection

/-! The retained wedge in (O.2) is inside the very same opened core.
A reduced word cannot bring its open chamber back even to a closed
representative. This identifies the core frontier in that chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

theorem opening_target_axis_eq_semicircle {d : ℝ} (hd : 0 < d) (z : ℍ) :
    z ∈ axisSet (QuotientGroup.mk (openingMatrix d)) ↔
      (z.re-1/2)^2+z.im^2 = openingAxisRadius d^2 := by
  let A := openingMatrix d
  let hA := openingMatrix_hyperbolic hd
  let a := hyperbolicAxis A hA
  have h : axisSet (QuotientGroup.mk A) = range a :=
    axisSet_eq_range _ a (isometry_hyperbolicAxis A hA) _
      (translationLength_pos A hA) (hyperbolicAxis_translates A hA)
  rw [h]
  exact openingMatrix_axis_iff hd z

theorem opening_other_exterior_under_old_root {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) {v : OpeningFoldIndex t} (hv : v.val ≠ rootVertex _) (s : Bool)
    {z : ℍ} (hz : z ∈ openingFoldExterior D d v s) :
    z.re^2+z.im^2 < z.re ∧ 0 < z.re := by
  rcases v with ⟨⟨p,hp⟩,hLeaf⟩
  cases p with
  | none => exact (hv rfl).elim
  | some p =>
    rw [openingFoldExterior,ite_eq_right hv] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    have hi : (if s then (1:Fin 3) else 2) ≠ 0 := by cases s <;> decide
    obtain ⟨h₁,h₂,_⟩ := actual_developed_nonroot_fold_between_target_sides D p hp hi hw
    exact ⟨h₁,h₂⟩

/-- Any point of the actual core frontier in an open part of the
physical chamber is on its one target axis. The finite target segment
lies in the closed chamber and exhausts the projected frontier. -/
theorem actual_opened_frontier_in_open_chamber_on_target_axis
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d)
    {U : Set ℍ} (hU : IsOpen U)
    (hDis : ∀ v s, Disjoint U (openingFoldExterior R.geometry.atlas d v s)) :
    U ∩ frontier (CoreCover.coreDomain (Deck (openingFoldSurfaceGroup R.geometry.atlas d hd.le))) ⊆
      axisSet (QuotientGroup.mk (openingMatrix d)) := by
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  intro z ⟨hzU,hzF⟩
  obtain ⟨w,⟨hwAx,_,hwSides⟩,hqw⟩ :=
    actual_opened_boundary_projected_above_cutoff_on_axis t R hd (openingRibHeight_pos hd)
      (mem_image_of_mem (OrbitSurface.projection l.group) hzF)
  have hwCircle := (opening_target_axis_eq_semicircle hd w).mp hwAx
  rw [openingAxisRadius_sq hd] at hwCircle
  have hwLevel : w.re^2+w.im^2-w.re = 1/d := by nlinarith only [hwCircle]
  have hwClosed (v : OpeningFoldIndex t.val) (s : Bool) : w ∉ openingFoldExterior D d v s := by
    by_cases hRoot : v.val = rootVertex _
    · rw [openingFoldExterior,ite_eq_left hRoot]
      cases s
      · have hDiv : 0 < 1+d := by positivity
        have hB := (div_le_iff₀ hDiv).mp hwSides.1
        have hEq : d*(w.re^2+w.im^2)+w.re = 1+(1+d)*w.re := by
          nlinarith only [congrArg (d*·) hwLevel, mul_div_cancel₀ (1:ℝ) hd.ne']
        change ¬d*(w.re^2+w.im^2)+w.re < 0
        rw [hEq]
        linarith only [hB]
      · change ¬1 < w.re
        exact not_lt_of_ge hwSides.2
    · intro hw
      have h := (opening_other_exterior_under_old_root D d hRoot s hw).1
      linarith only [h,hwLevel,one_div_pos.mpr hd]
  have he : z = w := opening_projection_eq_of_open_and_closed_chamber D hd.le Γ l rfl
    hU hDis hzU hwClosed hqw.symm
  rwa [he]

private def leftOpeningChamber (d : ℝ) : Set ℍ :=
  {z | z.re < 0 ∧ 0 < d*(z.re^2+z.im^2)+z.re}

private theorem isOpen_leftOpeningChamber (d : ℝ) : IsOpen (leftOpeningChamber d) := by
  have h : Continuous (fun z : ℍ => d*(z.re^2+z.im^2)+z.re) := by fun_prop
  exact (isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
    (isOpen_lt continuous_const h)

private theorem left_chamber_disjoint_exterior {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) (s : Bool) :
    Disjoint (leftOpeningChamber d) (openingFoldExterior D d v s) := by
  apply disjoint_left.mpr
  intro z hz he
  by_cases hRoot : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hRoot] at he
    cases s
    · exact lt_asymm hz.2 he
    · exact not_lt_of_ge hz.1.le ((zero_lt_one : (0:ℝ)<1).trans he)
  · exact lt_asymm hz.1 (opening_other_exterior_under_old_root D d hRoot s he).2

private theorem positive_barycentric_value {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
  rcases ha.eq_or_lt with he|h
  · rw [←he,zero_add] at hab
    simpa [←he,hab] using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)

private theorem left_chamber_inside_axis_isPreconnected {d : ℝ} (hd : 0 < d) :
    IsPreconnected (leftOpeningChamber d ∩
      {z : ℍ | (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2}) := by
  let r := 1/(2*d)
  let R := openingAxisRadius d
  let Q : Set ℂ := Metric.ball (0:ℂ) 1 ∩
    {u : ℂ | u.re < 0 ∧ 0 < kleinCircleForm (-r) r u ∧ kleinCircleForm (1/2) R u < 0}
  have hQ : Convex ℝ Q := by
    apply (convex_ball (0:ℂ) 1).inter
    intro u hu v hv a b ha hb hab
    change u.re < 0 ∧ 0 < kleinCircleForm (-r) r u ∧ kleinCircleForm (1/2) R u < 0 at hu
    change v.re < 0 ∧ 0 < kleinCircleForm (-r) r v ∧ kleinCircleForm (1/2) R v < 0 at hv
    change (a • u + b • v).re < 0 ∧ 0 < kleinCircleForm (-r) r (a • u + b • v) ∧
      kleinCircleForm (1/2) R (a • u + b • v) < 0
    rw [kleinCircleForm_combo _ _ _ _ _ _ hab,kleinCircleForm_combo _ _ _ _ _ _ hab]
    simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    have hRe := positive_barycentric_value ha hb hab (neg_pos.mpr hu.1) (neg_pos.mpr hv.1)
    have hArc := positive_barycentric_value ha hb hab (neg_pos.mpr hu.2.2) (neg_pos.mpr hv.2.2)
    exact ⟨by linarith only [hRe],positive_barycentric_value ha hb hab hu.2.1 hv.2.1,
      by linarith only [hArc]⟩
  have hRange : Q ⊆ range klein := by
    intro u hu
    exact ⟨kleinHomeomorph.symm ⟨u,hu.1⟩,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u,hu.1⟩)⟩
  have hPre := hQ.isPreconnected.preimage_of_isOpenMap klein_injective
    klein_chart_openEmbedding.isOpenMap hRange
  have hEq : klein ⁻¹' Q = leftOpeningChamber d ∩
      {z : ℍ | (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2} := by
    ext z
    show klein z ∈ Q ↔ _
    have hIn : klein z ∈ Metric.ball (0:ℂ) 1 := by simpa using klein_norm_lt_one z
    have hLeft : (klein z).re < 0 ↔ z.re < 0 := by
      change 2*z.re / kleinDenom z < 0 ↔ z.re < 0
      rw [div_lt_iff₀ (kleinDenom_pos z),zero_mul]
      constructor <;> intro h <;> linarith only [h]
    have hSmall : 0 < kleinCircleForm (-r) r (klein z) ↔ 0 < d*(z.re^2+z.im^2)+z.re := by
      rw [kleinCircleForm_pos_iff]
      have he : d*((z.re-(-r))^2+z.im^2-r^2) = d*(z.re^2+z.im^2)+z.re := by
        dsimp only [r]
        field_simp [hd.ne']
        ring
      rw [←he,mul_pos_iff_of_pos_left hd]
      exact sub_pos.symm
    have hLarge : kleinCircleForm (1/2) R (klein z) < 0 ↔
        (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2 := by
      simpa only [not_le, R] using not_congr (kleinCircleForm_nonneg_iff (1/2) R z)
    change (klein z ∈ Metric.ball (0:ℂ) 1 ∧ ((klein z).re < 0 ∧
      0 < kleinCircleForm (-r) r (klein z) ∧ kleinCircleForm (1/2) R (klein z) < 0)) ↔
      ((z.re < 0 ∧ 0 < d*(z.re^2+z.im^2)+z.re) ∧
        (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2)
    rw [hLeft,hSmall,hLarge]
    simp only [hIn,true_and,and_assoc]
  exact hEq ▸ hPre

/-- Every point of the physical open near wedge retained in (O.2)
belongs to the interior of the actual positive core. -/
theorem actual_native_opening_wedge_subset_core_interior
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d)
    (hR : d*openingAxisRadius d ≤ 1/4) :
    nativeOpeningWedge d ⊆ interior
      (CoreCover.coreDomain (Deck (openingFoldSurfaceGroup R.geometry.atlas d hd.le))) := by
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd.le
  let C := CoreCover.coreDomain (Deck Γ)
  let U := leftOpeningChamber d
  let V : Set ℍ := U ∩ {z | (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2}
  intro z hz
  have hV : z ∈ V := ⟨⟨hz.1.2.2,open_wedge_left_rib_sign hd hR hz⟩,hz.2⟩
  have hFront := actual_opened_frontier_in_open_chamber_on_target_axis t R hd
    (isOpen_leftOpeningChamber d) (left_chamber_disjoint_exterior D d)
  have hNo (w : ℍ) (hw : w ∈ V) : w ∉ frontier C := by
    intro hwF
    exact (ne_of_lt hw.2) ((opening_target_axis_eq_semicircle hd w).mp (hFront ⟨hw.1,hwF⟩))
  have hClosed := CoreCover.coreDomain_closed (Deck Γ)
  have hCover : V ⊆ interior C ∪ Cᶜ := by
    intro w hw
    by_cases hwC : w ∈ C
    · exact Or.inl ((mem_interior_iff_notMem_frontier hwC).mpr (hNo w hw))
    · exact Or.inr hwC
  have hzInner : (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2 := hV.2
  let y := Real.sqrt (openingAxisRadius d^2-(z.re-1/2)^2)
  have hSqPos : 0 < openingAxisRadius d^2-(z.re-1/2)^2 :=
    lt_of_lt_of_le (sq_pos_of_pos z.im_pos) (by linarith only [hzInner])
  have hy : 0 < y := Real.sqrt_pos.2 hSqPos
  let q := openingRailPoint z.re y hy
  have hY : y^2 = openingAxisRadius d^2-(z.re-1/2)^2 := Real.sq_sqrt hSqPos.le
  have hqAx : q ∈ axisSet (QuotientGroup.mk (openingMatrix d)) :=
    (opening_target_axis_eq_semicircle hd q).mpr (by
      change (z.re-1/2)^2+y^2 = openingAxisRadius d^2
      linarith only [hY])
  have hqC : q ∈ C := by
    have hqF : q ∈ closure C := (actual_opened_target_axis_on_convex_core_frontier D hd hqAx).1
    rwa [show closure C = C from hClosed.closure_eq] at hqF
  have hqU : q ∈ U := by
    change z.re < 0 ∧ 0 < d*(z.re^2+y^2)+z.re
    have hYz : z.im^2 < y^2 := by linarith only [hY,hzInner]
    have hMul := mul_lt_mul_of_pos_left hYz hd
    exact ⟨hV.1.1,by nlinarith only [hV.1.2,hMul]⟩
  obtain ⟨o,ho⟩ := (actual_opening_fold_finite_regular_core R d hd.le).1
  have hCl : closure (interior C) = C := WP.V5.Stage1.CoreDoubleSeam.closure_interior_domain C
    hClosed (CoreCover.coreDomain_convex _) o ho
  have hqCl : q ∈ closure (interior C) := hCl.symm ▸ hqC
  obtain ⟨w,hwU,hwI⟩ := mem_closure_iff.mp hqCl U (isOpen_leftOpeningChamber d) hqU
  have hwHalf := actual_opened_core_subset_target_half_disk D hd (interior_subset hwI)
  change d*(w.re^2+w.im^2-w.re)-1 ≤ 0 at hwHalf
  have hwCircle : (w.re-1/2)^2+w.im^2 ≤ openingAxisRadius d^2 := by
    have hwBound : w.re^2+w.im^2-w.re ≤ 1/d :=
      (le_div_iff₀ hd).mpr (by nlinarith only [hwHalf])
    rw [openingAxisRadius_sq hd]
    nlinarith only [hwBound]
  have hwStrict : (w.re-1/2)^2+w.im^2 < openingAxisRadius d^2 := by
    refine lt_of_le_of_ne hwCircle ?_
    intro he
    have hwAx := (opening_target_axis_eq_semicircle hd w).mpr he
    exact (actual_opened_target_axis_on_convex_core_frontier D hd hwAx).2 hwI
  have hDis : Disjoint (interior C) Cᶜ :=
    disjoint_left.mpr (fun _ h₁ h₂ => h₂ (interior_subset h₁))
  exact (left_chamber_inside_axis_isPreconnected hd).subset_left_of_subset_union
    isOpen_interior hClosed.isOpen_compl hDis hCover ⟨w,⟨hwU,hwStrict⟩,hwI⟩ hV

end WP.V5.Brownian.BC.OpeningHead
