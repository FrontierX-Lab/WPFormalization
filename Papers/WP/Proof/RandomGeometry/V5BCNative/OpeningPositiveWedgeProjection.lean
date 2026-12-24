import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldLift
import Papers.WP.Proof.Geometry.CuspOpeningNativeWedge
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Geometry.HyperbolicLoops
import Papers.WP.Proof.Geometry.HyperbolicMeasure

/-! The actual retained wedge projects injectively to the same opened
positive surface. The proof uses the genuine orbit action and all
actual signed terminal exteriors. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Topology ENNReal

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel WP.V5.Stage1.CoherentLift WP.V5.CuspOpening

/-- An open representative of the actual fold chamber cannot be
identified with a different representative anywhere in its closed chamber,
including on paired sides. -/
theorem opening_projection_eq_of_open_and_closed_chamber {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 ≤ d)
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (hΓ : Γ.val.group = (openingFoldSurfaceGroup D d hd).val.group)
    {U : Set ℍ} (hU : IsOpen U) (hDis : ∀ v s, Disjoint U (openingFoldExterior D d v s))
    {u v : ℍ} (hu : u ∈ U) (hv : ∀ i s, v ∉ openingFoldExterior D d i s)
    (hEq : OrbitSurface.projection l.group u = OrbitSurface.projection l.group v) : u = v := by
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff l.group u v).mp hEq
  have hDeck := (l.equivalence g).property
  change (l.equivalence g : PSL2) ∈ Γ.val.group at hDeck
  rw [hΓ,openingFoldSurfaceGroup_group] at hDeck
  obtain ⟨w,hw⟩ := hDeck
  have hMove : openingFoldHom D d w • u = v := by
    rw [hw,←l.projects g,mk_smul]
    exact hg
  by_cases hw0 : w = 1
  · rwa [hw0,map_one,one_smul] at hMove
  have hr := FreeGroup.isReduced_toWord (x:=w)
  have hn : w.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hw0
  rw [openingFoldHom_toWord] at hMove
  cases he : w.toWord with
  | nil => exact (hn he).elim
  | cons p l =>
    rw [he] at hr hMove
    have hOutside := opening_reduced_word_leaves_open_chamber D hd hU hDis p l hr hu
    rw [hMove] at hOutside
    exact (hv p.1 p.2 hOutside).elim

/-- The actual opened quotient is injective on any open region
lying strictly in its geometric chamber. -/
theorem opening_projection_injOn_of_disjoint_fold_exteriors {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 ≤ d)
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (hΓ : Γ.val.group = (openingFoldSurfaceGroup D d hd).val.group)
    {U : Set ℍ} (hU : IsOpen U) (hDis : ∀ v s, Disjoint U (openingFoldExterior D d v s)) :
    InjOn (OrbitSurface.projection l.group) U := by
  intro u hu v hv hEq
  exact opening_projection_eq_of_open_and_closed_chamber D hd Γ l hΓ hU hDis hu
    (fun i s => disjoint_left.mp (hDis i s) hv) hEq

theorem open_wedge_left_rib_sign {d : ℝ} (hd : 0 < d)
    (hR : d * openingAxisRadius d ≤ 1/4) {z : ℍ} (hz : z ∈ nativeOpeningWedge d) :
    0 < d*(z.re^2+z.im^2)+z.re := by
  have hPos : (z.im ∈ Ioo 0 (openingAxisRadius d)) ∧ (z.re ∈ Ioo (-wedgeWidth d z.im) 0) := hz.1
  let w := wedgeWidth d z.im
  have hSmall : d*z.im ≤ 1/4 := (mul_le_mul_of_nonneg_left hPos.1.2.le hd.le).trans hR
  have hCirc := wedgeWidth_circle hd z.im_pos.le hSmall
  have hDen := (seam_denominator_bounds hd z.im_pos.le hSmall).1
  have hLower : 0 < z.re+w := by linarith only [hPos.2.1]
  have hDiff : 0 < d*(z.re+w) := mul_pos hd hLower
  have hFactor : d*(z.re^2+z.im^2)+z.re = (z.re+w)*(1+d*(z.re-w)) := by
    change d*(w^2+z.im^2) = w at hCirc
    linear_combination hCirc
  have hPositive : 0 < 1+d*(z.re-w) := by
    change 7/8 ≤ 1-d*w at hDen
    nlinarith only [hDiff,hDen]
  rw [hFactor]
  exact mul_pos hLower hPositive

private theorem native_wedge_disjoint_opening_exteriors {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d)
    (hR : d * openingAxisRadius d ≤ 1/4) (v : OpeningFoldIndex t) (s : Bool) :
    Disjoint (nativeOpeningWedge d) (openingFoldExterior D d v s) := by
  refine disjoint_left.mpr ?_
  intro z hz hExt
  have hx : z.re < 0 := hz.1.2.2
  by_cases hRoot : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hRoot] at hExt
    cases s
    · have hSign : d*(z.re^2+z.im^2)+z.re < 0 := hExt
      exact (not_lt_of_ge (open_wedge_left_rib_sign hd hR hz).le) hSign
    · have hRight : 1 < z.re := hExt
      linarith only [hx,hRight]
  · rcases v with ⟨v,hLeaf⟩
    rcases v with ⟨a,ha⟩
    cases a with
    | none => exact hRoot rfl
    | some p =>
      rw [openingFoldExterior,ite_eq_right hRoot] at hExt
      obtain ⟨w,hw,rfl⟩ := hExt
      have hi : (if s then (1:Fin 3) else 2) ≠ 0 := by cases s <;> decide
      have hPos := (actual_developed_nonroot_fold_between_target_sides D p ha hi hw).2.1
      exact (not_lt_of_ge hx.le) hPos

/-- The physical retained wedge in (O.2) has no multiple counting
under the opened native projection. -/
theorem native_opening_wedge_projection_injOn {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d)
    (hR : d * openingAxisRadius d ≤ 1/4) :
    InjOn (OrbitSurface.projection (openingFoldCoherentLift D d hd.le).group) (nativeOpeningWedge d) :=
  opening_projection_injOn_of_disjoint_fold_exteriors D hd.le _ _ rfl
    (isOpen_nativeOpeningWedge d) (native_wedge_disjoint_opening_exteriors D hd hR)

/-- Every piece lying in the original open fold chamber keeps its
projection injective after the opening. In particular the two
projections preserve one-copy counting on any of the common old
interiors once its chamber membership is verified. -/
theorem original_and_opened_projection_injOn_common_chamber {t : FiniteTree}
    (R : FiniteRealization t) {d : ℝ} (hd : 0 ≤ d)
    {U : Set ℍ} (hU : IsOpen U)
    (hDis : ∀ v s, Disjoint U (openingFoldExterior R.geometry.atlas 0 v s)) :
    InjOn (OrbitSurface.projection R.cusps.lift.group) U ∧
      InjOn (OrbitSurface.projection (openingFoldCoherentLift R.geometry.atlas d hd).group) U := by
  let D := R.geometry.atlas
  have hOld : (actualGroup D R.geometry.holonomy).val.group =
      (openingFoldSurfaceGroup D 0 le_rfl).val.group :=
    (openingFoldGroup_zero_eq_old_holonomy D).symm
  refine ⟨opening_projection_injOn_of_disjoint_fold_exteriors D le_rfl _ _ hOld hU hDis,
    opening_projection_injOn_of_disjoint_fold_exteriors D hd _ _ rfl hU ?_⟩
  intro v s
  apply (hDis v s).mono_right
  intro z hz
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv] at hz ⊢
    cases s
    · change d*(z.re^2+z.im^2)+z.re < 0 at hz
      change (0:ℝ)*(z.re^2+z.im^2)+z.re < 0
      have h := (le_add_of_nonneg_left (mul_nonneg hd (by positivity))).trans_lt hz
      simpa only [zero_mul,zero_add] using h
    · exact hz
  · simpa only [openingFoldExterior,ite_eq_right hv] using hz

/-- The same no-multiple-counting clause at the physical lengths
and smallness regime of (O.2). -/
theorem physical_native_opening_wedge_projection_injOn :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {t : FiniteTree} (D : DevelopingAtlas (.inl t))
      {L Y : ℝ} (hL : 0 < L), 1 < Y → L*Y ≤ ε →
      InjOn (OrbitSurface.projection
        (openingFoldCoherentLift D (openingStrength L) (openingStrength_pos hL).le).group)
        (nativeOpeningWedge (openingStrength L)) := by
  obtain ⟨ε,A,hε,hA,hGeom⟩ := opening_local_smallness_at_physical_length
  refine ⟨ε,hε,?_⟩
  intro t D L Y hL hY hSmall
  obtain ⟨_,_,_,hR,_,_⟩ := hGeom L hL Y hY hSmall
  exact native_opening_wedge_projection_injOn D (openingStrength_pos hL) hR

/-- The measure on the actual projected retained wedge is the
pushforward of one copy of its native hyperbolic area. -/
theorem native_opening_wedge_projection_measurePreserving {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d)
    (hR : d * openingAxisRadius d ≤ 1/4) :
    let Γ := openingFoldSurfaceGroup D d hd.le
    let l := openingFoldCoherentLift D d hd.le
    let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
    let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
    let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
    let U := nativeOpeningWedge d
    MeasurePreserving (OrbitSurface.projection l.group) (volume.restrict U)
      ((OrbitSurface.area l.group).restrict (OrbitSurface.projection l.group '' U)) := by
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  exact OrbitSurface.measurePreserving_projection_area_restrict l.group
    (isOpen_nativeOpeningWedge d).measurableSet
    (native_opening_wedge_projection_injOn D hd hR)

/-- The actual positive quotient pays at most the original linear
support-area cost for the entire retained wedge projection. -/
theorem physical_native_opening_wedge_projected_area_le :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ {t : FiniteTree} (D : DevelopingAtlas (.inl t)) {L Y : ℝ}
        (hL : 0 < L), 1 < Y → L*Y ≤ ε →
        let d := openingStrength L
        let Γ := openingFoldSurfaceGroup D d (openingStrength_pos hL).le
        let l := openingFoldCoherentLift D d (openingStrength_pos hL).le
        let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
        let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
        let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
        OrbitSurface.area l.group (OrbitSurface.projection l.group '' nativeOpeningWedge d) ≤
          ENNReal.ofReal (C*L) := by
  obtain ⟨ε,A,hε,hA,hGeom⟩ := opening_local_smallness_at_physical_length
  refine ⟨ε,2*A,hε,mul_pos (by norm_num) hA,?_⟩
  intro t D L Y hL hY hSmall
  dsimp only
  let d := openingStrength L
  let hd := openingStrength_pos hL
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨_,_,_,hR,_,hAR⟩ := hGeom L hL Y hY hSmall
  rw [OrbitSurface.area_image l.group (isOpen_nativeOpeningWedge d).measurableSet
    (native_opening_wedge_projection_injOn D hd hR),native_opening_wedge_area_eq]
  have hSub : openingRetainedWedge d ⊆ openingWedgeRegion d (openingAxisRadius d) :=
    fun _ hp => ⟨Ioo_subset_Ioc_self hp.1.1,Ioo_subset_Icc_self hp.1.2⟩
  refine (lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl).trans
    ((openingWedge_hyperbolic_area_le hd hR).trans (ENNReal.ofReal_le_ofReal ?_))
  nlinarith only [hAR]

end WP.V5.Brownian.BC.OpeningHead
