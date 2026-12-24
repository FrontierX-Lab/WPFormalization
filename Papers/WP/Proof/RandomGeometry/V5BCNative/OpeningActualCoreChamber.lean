import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualCoreWedge

/-! The original common domain is determined by the actual paired
sides. The complete positive chamber is cut by the target waist
into its true convex core and the exterior. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening SideDevelopment
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- The closed chamber bounded by all the original physical folds
and the one replaced target side. -/
def openingPhysicalChamber {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ) : Set ℍ :=
  ⋂ v, ⋂ s, (openingFoldExterior D d v s)ᶜ

theorem mem_openingPhysicalChamber_iff {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (z : ℍ) :
    z ∈ openingPhysicalChamber D d ↔ ∀ v s, z ∉ openingFoldExterior D d v s := by
  simp only [openingPhysicalChamber,mem_iInter,mem_compl_iff]

theorem isClosed_openingPhysicalChamber {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ) :
    IsClosed (openingPhysicalChamber D d) :=
  isClosed_iInter fun v => isClosed_iInter fun s => (isOpen_openingFoldExterior D d v s).isClosed_compl

private theorem closed_klein_side_geodesicallyConvex (f : ℂ → ℝ)
    (hf : ∀ (u v : ℂ) (a b : ℝ), a+b=1 → f (a • u+b • v) = a*f u+b*f v) :
    GeodesicallyConvex (klein ⁻¹' {u | 0 ≤ f u}) := by
  apply geodesicallyConvex_of_klein_convex
  have hBall : range klein = Metric.ball (0:ℂ) 1 := by
    ext u
    constructor
    · rintro ⟨z,rfl⟩
      simpa using klein_norm_lt_one z
    · intro hu
      exact ⟨kleinHomeomorph.symm ⟨u,hu⟩,
        congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨u,hu⟩)⟩
  rw [image_preimage_eq_inter_range,hBall,inter_comm]
  refine (convex_ball (0:ℂ) 1).inter ?_
  intro u hu v hv a b ha hb hab
  change 0 ≤ f u at hu
  change 0 ≤ f v at hv
  change 0 ≤ f (a • u+b • v)
  rw [hf _ _ _ _ hab]
  exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

private theorem vertical_closed_side_geodesicallyConvex (c : ℝ) :
    GeodesicallyConvex {z : ℍ | c ≤ z.re} ∧ GeodesicallyConvex {z : ℍ | z.re ≤ c} := by
  constructor
  · have he : {z : ℍ | c ≤ z.re} = klein ⁻¹' {u | 0 ≤ kleinVerticalForm c u} := by
      ext z
      change c ≤ z.re ↔ 0 ≤ kleinVerticalForm c (klein z)
      have h := kleinVerticalForm_identity c z
      rw [←mul_nonneg_iff_of_pos_left (kleinDenom_pos z),h]
      constructor <;> intro hh <;> linarith only [hh]
    rw [he]
    exact closed_klein_side_geodesicallyConvex _ (kleinVerticalForm_combo c)
  · have he : {z : ℍ | z.re ≤ c} = klein ⁻¹' {u | 0 ≤ -kleinVerticalForm c u} := by
      ext z
      change z.re ≤ c ↔ 0 ≤ -kleinVerticalForm c (klein z)
      rw [neg_nonneg]
      simpa only [not_lt] using (not_congr (kleinVerticalForm_pos_iff c z)).symm
    rw [he]
    refine closed_klein_side_geodesicallyConvex _ (fun u v a b hab => ?_)
    rw [kleinVerticalForm_combo _ _ _ _ _ hab]
    ring

private theorem opened_left_closed_side_geodesicallyConvex {d : ℝ} (hd : 0 < d) :
    GeodesicallyConvex {z : ℍ | 0 ≤ d*(z.re^2+z.im^2)+z.re} := by
  let r := 1/(2*d)
  have hEq : {z : ℍ | 0 ≤ d*(z.re^2+z.im^2)+z.re} =
      klein ⁻¹' {w | 0 ≤ kleinCircleForm (-r) r w} := by
    ext z
    change 0 ≤ d*(z.re^2+z.im^2)+z.re ↔ 0 ≤ kleinCircleForm (-r) r (klein z)
    rw [kleinCircleForm_nonneg_iff]
    have he : d*((z.re-(-r))^2+z.im^2-r^2) = d*(z.re^2+z.im^2)+z.re := by
      dsimp only [r]
      field_simp [hd.ne']
      ring
    rw [←he,mul_nonneg_iff_of_pos_left hd]
    exact sub_nonneg
  rw [hEq]
  exact closed_klein_side_geodesicallyConvex _ (kleinCircleForm_combo (-r) r)

private theorem closed_opening_side_geodesicallyConvex {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 < d) (v : OpeningFoldIndex t) (s : Bool) :
    GeodesicallyConvex (openingFoldExterior D d v s)ᶜ := by
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv]
    cases s
    · have he : (if false then {z : ℍ | 1 < z.re} else {z | d*(z.re^2+z.im^2)+z.re < 0})ᶜ =
          {z : ℍ | 0 ≤ d*(z.re^2+z.im^2)+z.re} := by
        ext z
        change (¬ d*(z.re^2+z.im^2)+z.re < 0) ↔ 0 ≤ d*(z.re^2+z.im^2)+z.re
        exact not_lt
      change GeodesicallyConvex
        (if false then {z : ℍ | 1 < z.re} else {z | d*(z.re^2+z.im^2)+z.re < 0})ᶜ
      rw [he]
      exact opened_left_closed_side_geodesicallyConvex hd
    · have he : (if true then {z : ℍ | 1 < z.re} else {z | d*(z.re^2+z.im^2)+z.re < 0})ᶜ =
          {z : ℍ | z.re ≤ 1} := by
        ext z
        change (¬ 1 < z.re) ↔ z.re ≤ 1
        exact not_lt
      change GeodesicallyConvex
        (if true then {z : ℍ | 1 < z.re} else {z | d*(z.re^2+z.im^2)+z.re < 0})ᶜ
      rw [he]
      exact (vertical_closed_side_geodesicallyConvex 1).2
  · rw [openingFoldExterior,ite_eq_right hv]
    let j : Fin 3 := if s then 1 else 2
    let g := D.chart v.val * sideFrame j
    have he : ((fun z : ℍ => D.chart v.val • z) '' developedSideExterior j)ᶜ =
        (fun z : ℍ => g⁻¹ • z) ⁻¹' {z : ℍ | 0 ≤ z.re} := by
      ext z
      change (z ∉ (fun w : ℍ => D.chart v.val • w) '' developedSideExterior j) ↔ 0 ≤ (g⁻¹ • z).re
      have hIm : z ∈ (fun w : ℍ => D.chart v.val • w) '' developedSideExterior j ↔ (g⁻¹ • z).re < 0 := by
        rw [show g⁻¹ • z = (sideFrame j)⁻¹ • ((D.chart v.val)⁻¹ • z) by
          simp only [g,mul_inv_rev,mul_smul]]
        constructor
        · rintro ⟨w,hw,rfl⟩
          rwa [inv_smul_smul]
        · exact fun h => ⟨(D.chart v.val)⁻¹ • z,h,smul_inv_smul _ _⟩
      exact (not_congr hIm).trans not_lt
    change GeodesicallyConvex ((fun z : ℍ => D.chart v.val • z) '' developedSideExterior j)ᶜ
    rw [he]
    intro a ha u v hu hv w hw
    exact (vertical_closed_side_geodesicallyConvex 0).1 (fun z => g⁻¹ • a z)
      ((isometry_smul ℍ g⁻¹).comp ha) u v hu hv w hw

theorem openingPhysicalChamber_geodesicallyConvex {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 < d) : GeodesicallyConvex (openingPhysicalChamber D d) := by
  intro a ha u v hu hv w hw
  apply (mem_openingPhysicalChamber_iff D d (a w)).mpr
  intro i s
  exact closed_opening_side_geodesicallyConvex D hd i s a ha u v
    ((mem_openingPhysicalChamber_iff _ _ _).mp hu i s)
    ((mem_openingPhysicalChamber_iff _ _ _).mp hv i s) w hw

/-- The old chamber is exactly the right part of the positive chamber.
The only new part is across the actual old rail at real coordinate zero. -/
theorem original_chamber_eq_nonnegative_part_of_opening {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 ≤ d) :
    openingPhysicalChamber D 0 = openingPhysicalChamber D d ∩ {z | 0 ≤ z.re} := by
  ext z
  let v : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩
  rw [mem_inter_iff,mem_openingPhysicalChamber_iff,mem_openingPhysicalChamber_iff]
  constructor
  · intro hOld
    have hx : 0 ≤ z.re := by
      apply not_lt.mp
      intro h
      apply hOld v false
      simp only [openingFoldExterior,v,ite_true,Bool.false_eq_true,ite_false]
      change (0:ℝ)*(z.re^2+z.im^2)+z.re < 0
      simpa only [zero_mul,zero_add] using h
    refine ⟨?_,hx⟩
    intro i s he
    by_cases hi : i.val = rootVertex _
    · cases s
      · rw [openingFoldExterior,ite_eq_left hi] at he
        change d*(z.re^2+z.im^2)+z.re < 0 at he
        exact (not_lt_of_ge (add_nonneg (mul_nonneg hd (by positivity)) hx)) he
      · exact hOld i true (by simpa only [openingFoldExterior,ite_eq_left hi,ite_true] using he)
    · exact hOld i s (by simpa only [openingFoldExterior,ite_eq_right hi] using he)
  · rintro ⟨hNew,hx⟩ i s he
    by_cases hi : i.val = rootVertex _
    · cases s
      · rw [openingFoldExterior,ite_eq_left hi] at he
        change (0:ℝ)*(z.re^2+z.im^2)+z.re < 0 at he
        exact not_lt_of_ge hx (by simpa only [zero_mul,zero_add] using he)
      · exact hNew i true (by simpa only [openingFoldExterior,ite_eq_left hi,ite_true] using he)
    · exact hNew i s (by simpa only [openingFoldExterior,ite_eq_right hi] using he)

private theorem target_axis_meets_open_physical_chamber {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d) :
    (interior (openingPhysicalChamber D d) ∩ axisSet (QuotientGroup.mk (openingMatrix d))).Nonempty := by
  let y := Real.sqrt (1/d)
  have hy : 0 < y := Real.sqrt_pos.mpr (one_div_pos.mpr hd)
  let q := openingRailPoint 0 y hy
  have hh : y^2 = 1/d := Real.sq_sqrt (one_div_nonneg.mpr hd.le)
  refine ⟨q,?_,?_⟩
  · let U : Set ℍ := {z | z.re < 1 ∧ 0 < d*(z.re^2+z.im^2)+z.re ∧ z.re < z.re^2+z.im^2}
    have hScore : Continuous (fun z : ℍ => d*(z.re^2+z.im^2)+z.re) := by fun_prop
    have hNorm : Continuous (fun z : ℍ => z.re^2+z.im^2) := by fun_prop
    have hU : IsOpen U := (isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const hScore).inter (isOpen_lt UpperHalfPlane.continuous_re hNorm))
    have hSub : U ⊆ openingPhysicalChamber D d := by
      intro z hz
      apply (mem_openingPhysicalChamber_iff D d z).mpr
      intro v s he
      by_cases hv : v.val = rootVertex _
      · rw [openingFoldExterior,ite_eq_left hv] at he
        cases s
        · exact lt_asymm hz.2.1 he
        · exact lt_asymm hz.1 he
      · exact lt_asymm hz.2.2 (opening_other_exterior_under_old_root D d hv s he).1
    apply interior_maximal hSub hU
    change (0:ℝ) < 1 ∧ 0 < d*(0^2+y^2)+0 ∧ 0 < 0^2+y^2
    rw [hh]
    exact ⟨zero_lt_one,by simp [hd.ne'],by simpa using one_div_pos.mpr hd⟩
  · apply (opening_target_axis_eq_semicircle hd q).mpr
    change (0-1/2)^2+y^2 = openingAxisRadius d^2
    rw [hh,openingAxisRadius_sq hd]
    ring

/-- On the entire literal positive chamber the true core is exactly
its intersection with the inner half-plane of the actual target waist. -/
theorem actual_opened_core_eq_target_half_disk_in_physical_chamber
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let D := R.geometry.atlas
    let C := CoreCover.coreDomain (Deck (openingFoldSurfaceGroup D d hd.le))
    let P := openingPhysicalChamber D d
    P ∩ C = P ∩ openingTargetHalfDisk d := by
  let D := R.geometry.atlas
  let C := CoreCover.coreDomain (Deck (openingFoldSurfaceGroup D d hd.le))
  let P := openingPhysicalChamber D d
  let H := openingTargetHalfDisk d
  let V := interior (P ∩ H)
  have hPClosed : IsClosed P := isClosed_openingPhysicalChamber D d
  have hHClosed : IsClosed H := by
    have hLevel : Continuous (fun z : ℍ => d*(z.re^2+z.im^2-z.re)-1) := by fun_prop
    change IsClosed {z : ℍ | d*(z.re^2+z.im^2-z.re)-1 ≤ 0}
    exact isClosed_le hLevel continuous_const
  have hCClosed : IsClosed C := CoreCover.coreDomain_closed _
  have hCConv : GeodesicallyConvex C := CoreCover.coreDomain_convex _
  have hCH : C ⊆ H := actual_opened_core_subset_target_half_disk D hd
  have hPHConv : GeodesicallyConvex (P ∩ H) := by
    intro a ha s t hs ht r hr
    exact ⟨openingPhysicalChamber_geodesicallyConvex D hd a ha s t hs.1 ht.1 r hr,
      opening_target_half_disk_convex d a ha s t hs.2 ht.2 r hr⟩
  have hFront := actual_opened_frontier_in_open_chamber_on_target_axis t R hd
    (U:=interior P) isOpen_interior (fun v s => disjoint_left.mpr (fun z hz =>
      (mem_openingPhysicalChamber_iff D d z).mp (interior_subset hz) v s))
  have hCover : V ⊆ interior C ∪ Cᶜ := by
    intro z hz
    by_cases hzC : z ∈ C
    · left
      apply (mem_interior_iff_notMem_frontier hzC).mpr
      intro hzF
      have hzAx := hFront ⟨interior_mono inter_subset_left hz,hzF⟩
      exact opening_target_axis_not_mem_interior_half_disk hd hzAx (interior_mono inter_subset_right hz)
    · exact Or.inr hzC
  obtain ⟨a,haP,haAxis⟩ := target_axis_meets_open_physical_chamber D hd
  have haC : a ∈ C := by
    have haCl : a ∈ closure C := (actual_opened_target_axis_on_convex_core_frontier D hd haAxis).1
    rwa [hCClosed.closure_eq] at haCl
  obtain ⟨o,ho⟩ := (actual_opening_fold_finite_regular_core R d hd.le).1
  have hCClosure : closure (interior C) = C :=
    WP.V5.Stage1.CoreDoubleSeam.closure_interior_domain C hCClosed hCConv o ho
  obtain ⟨b,hbP,hbC⟩ := mem_closure_iff.mp (hCClosure.symm ▸ haC) (interior P) isOpen_interior haP
  have hbV : b ∈ V := by
    change b ∈ interior (P ∩ H)
    rw [interior_inter]
    exact ⟨hbP,interior_mono hCH hbC⟩
  have hDis : Disjoint (interior C) Cᶜ :=
    disjoint_left.mpr (fun _ h₁ h₂ => h₂ (interior_subset h₁))
  have hV : V ⊆ interior C :=
    (WP.V5.Stage1.CoreInterior.geodesic_convex_interior_preconnected _ hPHConv).subset_left_of_subset_union
      isOpen_interior hCClosed.isOpen_compl hDis hCover ⟨b,hbV,hbC⟩
  have hVClosure : closure V = P ∩ H :=
    WP.V5.Stage1.CoreDoubleSeam.closure_interior_domain _ (hPClosed.inter hHClosed) hPHConv b hbV
  have hPC : P ∩ H ⊆ C := hVClosure ▸ closure_minimal (hV.trans interior_subset) hCClosed
  exact subset_antisymm (fun _ h => ⟨h.1,hCH h.2⟩) (fun _ h => ⟨h.1,hPC h⟩)

/-- On the unchanged side of the rail, the positive core retains
exactly the part of the original old chamber below the new waist. -/
theorem actual_positive_core_unchanged_side_eq_retained_old_chamber
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let D := R.geometry.atlas
    let C := CoreCover.coreDomain (Deck (openingFoldSurfaceGroup D d hd.le))
    (openingPhysicalChamber D d ∩ C) ∩ {z | 0 ≤ z.re} =
      openingPhysicalChamber D 0 ∩ openingTargetHalfDisk d := by
  dsimp only
  rw [actual_opened_core_eq_target_half_disk_in_physical_chamber t R hd,
    original_chamber_eq_nonnegative_part_of_opening R.geometry.atlas hd.le]
  ext z
  simp only [mem_inter_iff,mem_ofPred_eq]
  tauto

end WP.V5.Brownian.BC.OpeningHead
