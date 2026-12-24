import Papers.WP.Proof.Geometry.CompactConvexTrueFaces
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldLift
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Papers.WP.Proof.Local.CoreCover.CoreHull

/-! The new target axis belongs to the frontier of the literal convex
core of the actual positive fold group. The proof confines its actual
orbit to the inner half-disk by its signed developed fold words. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Set Filter
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

private def targetAxisLevel (d : ℝ) (z : ℍ) : ℝ := d*(z.re^2+z.im^2-z.re)-1

/-- The normalized closed inner half-plane for the actual target axis. -/
def openingTargetHalfDisk (d : ℝ) : Set ℍ := {z | targetAxisLevel d z ≤ 0}

private theorem target_axis_level_after_pairing (d : ℝ) (z : ℍ) :
    targetAxisLevel d (openingMatrix d • z) =
      targetAxisLevel d z / Complex.normSq ((d:ℂ)*(z:ℂ)+1) := by
  let w := openingMatrix d • z
  let B := Complex.normSq ((d:ℂ)*(z:ℂ)+1)
  have hB : 0 < B := opening_relative_denominator_positive d z
  have hNorm (x : ℍ) : Complex.normSq ((x:ℂ)-1) = (x.re-1)^2+x.im^2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
      UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    ring
  have hZ : Complex.normSq (z:ℂ) = z.re^2+z.im^2 := by
    rw [Complex.normSq_apply]
    change z.re*z.re+z.im*z.im = _
    ring
  have hDen : B = d^2*(z.re^2+z.im^2)+2*d*z.re+1 := by
    dsimp only [B]
    rw [Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      zero_mul,sub_zero,add_zero,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    ring
  have hRadius : (w.re-1)^2+w.im^2 = (z.re^2+z.im^2)/B := by
    rw [←hNorm w]
    change Complex.normSq (((openingMatrix d • z:ℍ):ℂ)-1) = _
    rw [opening_matrix_complex_sub_one,Complex.normSq_div,hZ]
  have hRe : w.re-1 = (d*(z.re^2+z.im^2)+z.re)/B := opening_matrix_relative_real d z
  change d*(w.re^2+w.im^2-w.re)-1 = targetAxisLevel d z / B
  rw [show w.re^2+w.im^2-w.re = ((w.re-1)^2+w.im^2)+(w.re-1) by ring,
    hRadius,hRe,targetAxisLevel]
  field_simp [hB.ne']
  rw [hDen]
  ring

theorem opening_target_pairing_preserves_half_disk (d : ℝ) (z : ℍ) :
    (QuotientGroup.mk (openingMatrix d):PSL2) • z ∈ openingTargetHalfDisk d ↔
      z ∈ openingTargetHalfDisk d := by
  change targetAxisLevel d (openingMatrix d • z) ≤ 0 ↔ targetAxisLevel d z ≤ 0
  rw [target_axis_level_after_pairing,div_le_iff₀ (opening_relative_denominator_positive d z),zero_mul]

private theorem opening_target_pairing_inverse_preserves_half_disk (d : ℝ) (z : ℍ) :
    (QuotientGroup.mk (openingMatrix d):PSL2)⁻¹ • z ∈ openingTargetHalfDisk d ↔
      z ∈ openingTargetHalfDisk d := by
  have h := opening_target_pairing_preserves_half_disk d
    ((QuotientGroup.mk (openingMatrix d):PSL2)⁻¹ • z)
  rwa [smul_inv_smul,iff_comm] at h

private def targetKleinForm (d : ℝ) (w : ℂ) : ℝ := (d+1)*w.im-d*w.re+d-1

private theorem target_axis_level_klein (d : ℝ) (z : ℍ) :
    kleinDenom z * targetKleinForm d (klein z) = 2*targetAxisLevel d z := by
  change kleinDenom z*((d+1)*((z.re^2+z.im^2-1)/kleinDenom z) -
    d*(2*z.re/kleinDenom z)+d-1) = _
  field_simp [(kleinDenom_pos z).ne']
  unfold targetAxisLevel kleinDenom
  ring

private theorem opening_half_disk_klein_iff (d : ℝ) (z : ℍ) :
    z ∈ openingTargetHalfDisk d ↔ targetKleinForm d (klein z) ≤ 0 := by
  change targetAxisLevel d z ≤ 0 ↔ _
  have h := target_axis_level_klein d z
  constructor
  · intro he
    apply (mul_le_mul_iff_right₀ (kleinDenom_pos z)).mp
    rw [mul_zero,h]
    linarith only [he]
  · intro he
    have hProd := mul_nonpos_of_nonneg_of_nonpos (kleinDenom_pos z).le he
    rw [h] at hProd
    linarith only [hProd]

theorem opening_target_half_disk_convex (d : ℝ) : geodesicallyConvex (openingTargetHalfDisk d) := by
  apply WP.Geometry.HyperbolicModel.FiniteCut.geodesicallyConvex_of_klein_convex
  have he : klein '' openingTargetHalfDisk d =
      Metric.ball (0:ℂ) 1 ∩ {w | targetKleinForm d w ≤ 0} := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨?_,(opening_half_disk_klein_iff d z).mp hz⟩
      simpa only [Metric.mem_ball,dist_zero_right] using klein_norm_lt_one z
    · rintro ⟨hw,hForm⟩
      have hw' : ‖w‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hw
      let z : ℍ := ⟨inverseKlein w,inverseKlein_im_pos w hw'⟩
      have hz : klein z = w := klein_inverseKlein w hw'
      exact ⟨z,(opening_half_disk_klein_iff d z).mpr (hz.symm ▸ hForm),hz⟩
  rw [he]
  refine (convex_ball _ _).inter ?_
  intro x hx y hy a b ha hb hab
  change targetKleinForm d (a • x+b • y) ≤ 0
  have he' : targetKleinForm d (a • x+b • y) =
      a*targetKleinForm d x+b*targetKleinForm d y := by
    simp only [targetKleinForm,Complex.add_re,Complex.add_im,Complex.smul_re,
      Complex.smul_im,smul_eq_mul]
    linear_combination (1-d)*hab
  rw [he']
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)

private theorem isClosed_openingTargetHalfDisk (d : ℝ) : IsClosed (openingTargetHalfDisk d) := by
  unfold openingTargetHalfDisk targetAxisLevel
  exact isClosed_le (by fun_prop) continuous_const

private def openingInnerBasePoint (d : ℝ) (hd : 0 < d) : ℍ :=
  ⟨⟨1/2,Real.sqrt (1/4+1/(2*d))⟩,Real.sqrt_pos.2 (by positivity)⟩

private theorem openingInnerBasePoint_mem (d : ℝ) (hd : 0 < d) :
    openingInnerBasePoint d hd ∈ openingFoldBaseRegion ∩ openingTargetHalfDisk d := by
  let y := Real.sqrt (1/4+1/(2*d))
  have hy : y^2 = 1/4+1/(2*d) := Real.sq_sqrt (by positivity)
  constructor
  · change (0:ℝ) < 1/2 ∧ (1/2:ℝ) < 1 ∧ (1/2:ℝ) < (1/2:ℝ)^2+y^2
    refine ⟨by norm_num,by norm_num,?_⟩
    have hPos : 0 < (1:ℝ)/(2*d) := by positivity
    rw [hy]
    linarith only [hPos]
  · change d*((1/2:ℝ)^2+y^2-1/2)-1 ≤ 0
    rw [hy]
    have hId : d*((1/2:ℝ)^2+(1/4+1/(2*d))-1/2)-1 = -(1/2:ℝ) := by
      field_simp [hd.ne']
      ring
    rw [hId]
    norm_num

private theorem nonroot_exterior_in_target_half_disk {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 ≤ d) {v : OpeningFoldIndex t}
    (hv : v.val ≠ rootVertex _) (s : Bool) {z : ℍ} (hz : z ∈ openingFoldExterior D d v s) :
    z ∈ openingTargetHalfDisk d := by
  cases v with
  | mk v hLeaf =>
    rcases v with ⟨a,ha⟩
    cases a with
    | none => exact (hv rfl).elim
    | some p =>
      rw [openingFoldExterior,ite_eq_right hv] at hz
      change z ∈ (fun w : ℍ => D.chart (addressVertex (.inl t) p ha) • w) ''
        developedSideExterior (if s then 1 else 2) at hz
      obtain ⟨w,hw,rfl⟩ := hz
      have hi : (if s then (1:Fin 3) else 2) ≠ 0 := by cases s <;> decide
      have h := (actual_developed_nonroot_fold_between_target_sides D p ha hi hw).1
      change d*((D.chart (addressVertex (.inl t) p ha) • w).re^2 +
        (D.chart (addressVertex (.inl t) p ha) • w).im^2 -
        (D.chart (addressVertex (.inl t) p ha) • w).re)-1 ≤ 0
      have hSign := mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr h.le)
      linarith only [hSign]

private theorem opened_reduced_word_stays_target_half_disk {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d)
    (l : List (OpeningFoldIndex t × Bool)) (hl : FreeGroup.IsReduced l) :
    openingFoldWord D d l • openingInnerBasePoint d hd ∈ openingTargetHalfDisk d := by
  induction l with
  | nil => simpa [openingFoldWord] using (openingInnerBasePoint_mem d hd).2
  | cons p l ih =>
    by_cases hp : p.1.val = rootVertex _
    · have hTail : FreeGroup.IsReduced l := by
        cases l with
        | nil => simp
        | cons q l => exact (FreeGroup.isReduced_cons_cons.mp hl).2
      have h := ih hTail
      change (openingFoldLetter D d p * openingFoldWord D d l) • openingInnerBasePoint d hd ∈ _
      rw [mul_smul,openingFoldLetter,openingFoldGenerator,ite_eq_left hp]
      cases hSign : p.2
      · exact (opening_target_pairing_inverse_preserves_half_disk d _).mpr h
      · exact (opening_target_pairing_preserves_half_disk d _).mpr h
    · exact nonroot_exterior_in_target_half_disk D hd.le hp p.2
        (opening_reduced_word_in_exterior D hd.le p l hl (openingInnerBasePoint_mem d hd).1)

/-- The real opened group confines its actual convex core to the
closed inner half-plane of the new target axis. -/
theorem actual_opened_core_subset_target_half_disk {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d) :
    coreDomain (openingFoldSurfaceGroup D d hd.le).val.group ⊆ openingTargetHalfDisk d := by
  let H := (openingFoldHom D d).range
  let C : Set ℍ := ⋂ g : H, (fun z : ℍ => (g:PSL2) • z) ⁻¹' openingTargetHalfDisk d
  have hC : IsClosed C := isClosed_iInter fun g =>
    (isClosed_openingTargetHalfDisk d).preimage (continuous_const_smul (g:PSL2))
  have hConv : geodesicallyConvex C := by
    intro a ha s t hs ht r hr
    apply mem_iInter.mpr
    intro g
    apply opening_target_half_disk_convex d (fun x => (g:PSL2) • a x)
      ((isometry_smul ℍ (g:PSL2)).comp ha) s t
      (mem_iInter.mp hs g) (mem_iInter.mp ht g) r hr
  have hNon : C.Nonempty := by
    refine ⟨openingInnerBasePoint d hd,mem_iInter.mpr ?_⟩
    intro g
    obtain ⟨x,hx⟩ := g.property
    change (g:PSL2) • openingInnerBasePoint d hd ∈ openingTargetHalfDisk d
    rw [←hx,openingFoldHom_toWord]
    exact opened_reduced_word_stays_target_half_disk D hd x.toWord FreeGroup.isReduced_toWord
  have hInv (g : H) (z : ℍ) (hz : z ∈ C) : (g:PSL2) • z ∈ C := by
    apply mem_iInter.mpr
    intro f
    have h := mem_iInter.mp hz (f*g)
    change ((f:PSL2)*(g:PSL2)) • z ∈ openingTargetHalfDisk d at h
    change (f:PSL2) • ((g:PSL2) • z) ∈ openingTargetHalfDisk d
    simpa only [mul_smul] using h
  have hSub : C ⊆ openingTargetHalfDisk d := by
    intro z hz
    have h := mem_iInter.mp hz 1
    change (1:PSL2) • z ∈ openingTargetHalfDisk d at h
    simpa only [one_smul] using h
  exact (coreDomain_subset_invariant_convex H C hC hConv hNon hInv).trans hSub

private theorem target_axis_zero_not_interior {d : ℝ} (hd : 0 < d) {z : ℍ}
    (hz : targetAxisLevel d z = 0) : z ∉ interior (openingTargetHalfDisk d) := by
  intro hInterior
  let U := klein '' interior (openingTargetHalfDisk d)
  have hU : IsOpen U :=
    (WP.Geometry.HyperbolicModel.ConvexDomain.klein_chart_openEmbedding).isOpenMap _ isOpen_interior
  have hzU : klein z ∈ U := mem_image_of_mem _ hInterior
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hU (klein z) hzU
  let w : ℂ := klein z - ((ε/2:ℝ):ℂ)
  have hDist : dist w (klein z) = ε/2 := by
    rw [dist_eq_norm]
    have he : w-klein z = -((ε/2:ℝ):ℂ) := by dsimp [w]; abel
    rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
  have hW : w ∈ U := hBall (by rw [Metric.mem_ball,hDist]; linarith only [hε])
  obtain ⟨x,hx,hxW⟩ := hW
  have hNon : targetKleinForm d w ≤ 0 :=
    hxW ▸ (opening_half_disk_klein_iff d x).mp (interior_subset hx)
  have hZero : targetKleinForm d (klein z) = 0 := by
    have h := target_axis_level_klein d z
    rw [hz,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (kleinDenom_pos z).ne'
  have hPos := mul_pos hd (half_pos hε)
  have hChange : targetKleinForm d w = targetKleinForm d (klein z)+d*(ε/2) := by
    simp only [w,targetKleinForm,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    ring
  rw [hChange,hZero,zero_add] at hNon
  exact not_lt_of_ge hNon hPos

/-- The target axis never meets the interior of its own closed half-plane. -/
theorem opening_target_axis_not_mem_interior_half_disk {d : ℝ} (hd : 0 < d) {z : ℍ}
    (hz : z ∈ axisSet (QuotientGroup.mk (openingMatrix d) : PSL2)) :
    z ∉ interior (openingTargetHalfDisk d) := by
  let A := openingMatrix d
  let hA := openingMatrix_hyperbolic hd
  rw [axisSet_eq_range _ (hyperbolicAxis A hA)
    (isometry_hyperbolicAxis A hA) (translationLength A) (translationLength_pos A hA)
    (hyperbolicAxis_translates A hA)] at hz
  have h := (openingMatrix_axis_iff hd z).mp hz
  rw [openingAxisRadius_sq hd] at h
  have he : z.re^2+z.im^2-z.re = 1/d := by nlinarith only [h]
  apply target_axis_zero_not_interior hd
  rw [targetAxisLevel,he,one_div,mul_inv_cancel₀ hd.ne',sub_self]

/-- The primitive target waist is on the frontier of the literal
convex core of the actual positive degree-one group. The axis and
the core are those of the same generated subgroup. -/
theorem actual_opened_target_axis_on_convex_core_frontier {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d) :
    axisSet (QuotientGroup.mk (openingMatrix d) : PSL2) ⊆
      frontier (coreDomain (openingFoldSurfaceGroup D d hd.le).val.group) := by
  let Γ := openingFoldSurfaceGroup D d hd.le
  let A := openingMatrix d
  let a : PSL2 := QuotientGroup.mk A
  let v : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩
  have hA : 2 < |Matrix.trace A.val| := openingMatrix_hyperbolic hd
  have ha : IsAxial a := (isAxial_mk_iff A).mpr hA
  have hMem : a ∈ Γ.val.group := by
    have he : (openingFoldDeckElement D d hd.le v : PSL2) = a := by
      simp only [openingFoldDeckElement,openingFoldGenerator,v,a,A,ite_true]
    rw [←he]
    exact (openingFoldDeckElement D d hd.le v).property
  have hSub := actual_opened_core_subset_target_half_disk D hd
  intro z hz
  have hCore := axisSet_subset_core Γ.val.group a hMem ha hz
  change z ∈ closure (coreDomain Γ.val.group) \ interior (coreDomain Γ.val.group)
  exact ⟨subset_closure hCore,fun hw =>
    opening_target_axis_not_mem_interior_half_disk hd hz (interior_mono hSub hw)⟩

end WP.V5.Brownian.BC.OpeningHead
