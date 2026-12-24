import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinContactRoof
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicOpenEdgeSites

/-! Holding the two original sites of a side fixed yields the actual
supporting plane across that side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

private theorem origin_positive_slope_perturbation (W X J : ℂ → ℝ)
    (hSuper : ∀ η : ℝ, 0 < η → {u | η ≤ W u}.Finite)
    (hW : ∀ u : ℂ, 0 ≤ W u) (hX : Continuous X) (hJ : Continuous J)
    (hMaj : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u)
    (hZero : ∀ u : ℂ, ‖u‖ = 1 → J u = 0 → 0 < X u)
    (hStrict : ∀ u : ℂ, ‖u‖ = 1 → J u < 0 → W u < X u)
    (d : ℂ) (hd : ‖d‖ = 1) (hNeg : J d < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u + ε * J u := by
  let K := sphere (0 : ℂ) 1 ∩ {u | J u ≤ 0}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le hJ continuous_const)
  have hdK : d ∈ K := ⟨mem_sphere.mpr (by rwa [dist_zero_right]),hNeg.le⟩
  have hU (u : ℂ) (hu : u ∈ K) : ‖u‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using hu.1
  obtain ⟨v,hv,hMin⟩ := hK.exists_isMinOn ⟨d,hdK⟩ hX.continuousOn
  let η := X v / 2
  have hXP : 0 < X v := by
    have hvJ : J v ≤ 0 := hv.2
    rcases lt_or_eq_of_le hvJ with h | h
    · exact (hW v).trans_lt (hStrict v (hU v hv) h)
    · exact hZero v (hU v hv) h
  have hη : 0 < η := half_pos hXP
  have hBound (u : ℂ) (hu : u ∈ K) : 2 * η ≤ X u := by
    have hv' : X v ≤ X u := hMin hu
    dsimp only [η]
    linarith only [hv']
  let E : Set ℂ := {u | ‖u‖ = 1 ∧ J u < 0 ∧ η ≤ W u}
  have hE : E.Finite := (hSuper η hη).subset (fun u hu => hu.2.2)
  let slack (u : ℂ) := X u - W u
  let L := insert η (slack '' E)
  have hL : L.Finite := (hE.image slack).insert η
  obtain ⟨m,hm,hSmall⟩ := exists_min_image L id hL ⟨η,mem_insert _ _⟩
  have hmP : 0 < m := by
    rcases mem_insert_iff.mp hm with hm | hm
    · exact hm ▸ hη
    · obtain ⟨u,hu,rfl⟩ := hm
      exact sub_pos.mpr (hStrict u hu.1 hu.2.1)
  have hGap (u : ℂ) (hu : ‖u‖ = 1) (hju : J u < 0) : m ≤ X u - W u := by
    by_cases he : η ≤ W u
    · exact hSmall _ (mem_insert_of_mem _ ⟨u,⟨hu,hju,he⟩,rfl⟩)
    · have hX := hBound u ⟨mem_sphere.mpr (by rwa [dist_zero_right]),hju.le⟩
      have hηm : m ≤ η := hSmall η (mem_insert _ _)
      linarith
  obtain ⟨x,_,hJMin⟩ := hK.exists_isMinOn ⟨d,hdK⟩ hJ.continuousOn
  let B := 1 + |J x|
  have hB : 0 < B := by positivity
  let ε := m / B
  have hε : 0 < ε := div_pos hmP hB
  refine ⟨ε,hε,?_⟩
  intro u hu
  by_cases hn : 0 ≤ J u
  · exact (hMaj u hu).trans (le_add_of_nonneg_right (mul_nonneg hε.le hn))
  have hju : J u < 0 := lt_of_not_ge hn
  have hA : J x ≤ J u := hJMin ⟨mem_sphere.mpr (by rwa [dist_zero_right]),hju.le⟩
  have hNeg : -B ≤ J u := by dsimp only [B]; linarith only [hA,neg_abs_le (J x)]
  have hMul := mul_le_mul_of_nonneg_left hNeg hε.le
  have hEq : ε * (-B) = -m := by dsimp only [ε]; field_simp [hB.ne']
  rw [hEq] at hMul
  linarith only [hMul,hGap u hu hju]

/-- A genuine chord between distinct ideal points has original ideal
directions strictly on its other side. -/
theorem actual_origin_ideal_chord_has_opposite_point (a b : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ orient a b d < 0 := by
  by_contra! h
  have hBall : closedBall (0 : ℂ) 1 ⊆ {u | 0 ≤ orient a b u} := by
    rw [←convexHull_sphere_eq_closedBall _ zero_le_one]
    exact convexHull_orient_nonneg a b _ (fun u hu => h u (by
      simpa only [mem_sphere,dist_zero_right] using hu))
  have ha' : a ∈ closedBall (0 : ℂ) 1 := by simpa [mem_closedBall,dist_zero_right] using ha.le
  have hb' : b ∈ closedBall (0 : ℂ) 1 := by simpa [mem_closedBall,dist_zero_right] using hb.le
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let m := midpoint ℝ a b
  have hm : m ∈ ball (0 : ℂ) 1 := by
    have hs := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset ha' hb' hab
      (midpoint_mem_openSegment a b)
    simpa only [interior_closedBall'] using hs
  have hInside : m ∈ interior {u | 0 ≤ orient a b u} :=
    interior_maximal (ball_subset_closedBall.trans hBall) isOpen_ball hm
  have he : orient a b m = 0 := by
    have h₂ : ((1 / 2 : ℝ) + 1 / 2) = 1 := by norm_num
    have hM : m = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
      rw [show m = midpoint ℝ a b from rfl,midpoint_eq_smul_add,smul_add,invOf_eq_inv,one_div]
    rw [hM,orient_combo a b a b _ _ h₂,orient_self_left,orient_self_right]
    ring
  exact (interior_orient_pos a b m hab hInside).ne' he

/-- Any affine difference vanishing at the two fixed sites is a
scalar multiple of the physical side orientation. -/
theorem actual_origin_affine_difference_on_side (a b : ℂ) (hab : a ≠ b)
    (x y z : ℝ) (ha : x + y * a.re + z * a.im = 0)
    (hb : x + y * b.re + z * b.im = 0) :
    ∃ t : ℝ, ∀ u : ℂ, x + y * u.re + z * u.im = t * orient a b u := by
  let r := b.re - a.re
  let s := b.im - a.im
  have hDir : y * r + z * s = 0 := by dsimp only [r,s]; linarith only [ha,hb]
  have hCoeffs : ∃ t : ℝ, y = -t * s ∧ z = t * r := by
    by_cases hr : r = 0
    · have hs : s ≠ 0 := by
        intro hs
        apply hab
        apply Complex.ext
        · exact (sub_eq_zero.mp hr).symm
        · exact (sub_eq_zero.mp hs).symm
      refine ⟨-y / s,?_ ,?_⟩
      · field_simp [hs]
      · have hz : z = 0 := by
          rw [hr,mul_zero,zero_add] at hDir
          exact (mul_eq_zero.mp hDir).resolve_right hs
        rw [hz,hr,mul_zero]
    · refine ⟨z/r,?_,(div_mul_cancel₀ _ hr).symm⟩
      calc
        y = (-z * s)/r := (eq_div_iff hr).mpr (by linarith only [hDir])
        _ = -(z/r)*s := by ring
  obtain ⟨t,hy,hz⟩ := hCoeffs
  refine ⟨t,fun u => ?_⟩
  have hA : x = -(y * a.re) - z * a.im := by linarith only [ha]
  rw [hA,hy,hz]
  simp only [orient,cross,Complex.sub_re,Complex.sub_im,r,s]
  ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A true supporting face bounded by two original positive site contacts
has a distinct supporting face on the other side of that physical chord.
Its slope is the unique maximal slope in that direction. -/
theorem actual_origin_opposite_contact_plane (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (x y z : ℝ) :
    let W := originKleinBoundaryWeight Γ P
    let X (u : ℂ) := x + y * u.re + z * u.im
    let J := orient a b
    let F (t : ℝ) := ∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u + t * J u
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) →
    0 < W a → W a = X a → 0 < W b → W b = X b →
    (∀ u : ℂ, ‖u‖ = 1 → J u < 0 → W u < X u) →
    ∃ (t : ℝ) (c : ℂ), 0 < t ∧ ‖c‖ = 1 ∧ J c < 0 ∧
      W c = X c + t * J c ∧ F t ∧ ∀ s : ℝ, F s → s ≤ t := by
  intro W X J F hMaj hPa hEqA hPb hEqB hStrict
  obtain ⟨d,hd,hNeg⟩ := actual_origin_ideal_chord_has_opposite_point a b ha hb hab
  let U : Set ℝ := {t | F t}
  have hX : Continuous X := by dsimp only [X]; fun_prop
  have hJ : Continuous J := by
    change Continuous (fun u : ℂ => orient a b u)
    unfold orient cross
    fun_prop
  have hZero (u : ℂ) (hu : ‖u‖ = 1) (he : J u = 0) : 0 < X u := by
    rcases originKlein_ideal_point_on_line ha hb hu hab he with rfl | rfl
    · exact hEqA ▸ hPa
    · exact hEqB ▸ hPb
  have hSuper := actual_origin_boundary_weight_superlevel_finite Γ P p hp hP
  have hW := originKleinBoundaryWeight_nonneg Γ P
  obtain ⟨ε,hε,hεF⟩ := origin_positive_slope_perturbation W X J
    hSuper hW hX hJ hMaj hZero hStrict d hd hNeg
  have hU : U.Nonempty := ⟨ε,hεF⟩
  have hBdd : BddAbove U := by
    refine ⟨(W d - X d)/J d,?_⟩
    intro t ht
    apply (le_div_iff_of_neg hNeg).mpr
    have h := ht d hd
    linarith only [h]
  have hClosed : IsClosed U := by
    have hU' : U = ⋂ u : {u : ℂ // ‖u‖ = 1}, {t : ℝ | W u ≤ X u + t * J u} := by
      ext t
      simp only [U,Set.mem_ofPred_eq,mem_iInter,Subtype.forall,F]
    rw [hU']
    exact isClosed_iInter (fun u => isClosed_le continuous_const (by fun_prop))
  let t := sSup U
  have ht : F t := hClosed.csSup_mem hU hBdd
  have hMax (s : ℝ) (hs : F s) : s ≤ t := le_csSup hBdd hs
  have htP : 0 < t := hε.trans_le (hMax ε hεF)
  have hEnd : ∃ c : ℂ, ‖c‖ = 1 ∧ J c < 0 ∧ W c = X c + t * J c := by
    by_contra! h
    let Y (u : ℂ) := X u + t * J u
    have hY : Continuous Y := by dsimp only [Y]; fun_prop
    have hYZero (u : ℂ) (hu : ‖u‖ = 1) (he : J u = 0) : 0 < Y u := by
      simpa only [Y,he,mul_zero,add_zero] using hZero u hu he
    have hYStrict (u : ℂ) (hu : ‖u‖ = 1) (hne : J u < 0) : W u < Y u :=
      lt_of_le_of_ne (ht u hu) (h u hu hne)
    obtain ⟨β,hβ,hβF⟩ := origin_positive_slope_perturbation W Y J
      hSuper hW hY hJ ht hYZero hYStrict d hd hNeg
    have hMore : F (t + β) := by
      intro u hu
      rw [add_mul,←add_assoc]
      exact hβF u hu
    linarith only [hMax (t+β) hMore,hβ]
  obtain ⟨c,hc,hSign,hEq⟩ := hEnd
  exact ⟨t,c,htP,hc,hSign,hEq,ht,hMax⟩

set_option maxHeartbeats 1800000 in
-- The two actual hulls use the exact affine heights across every ideal point of the side.
/-- The other original face at a physical side is unique. Its contact hull
meets the first exactly in that side. -/
theorem actual_origin_physical_positive_site_side_paired (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (x y z : ℝ) :
    let W := originKleinBoundaryWeight Γ P
    let X (u : ℂ) := x + y * u.re + z * u.im
    let J := orient a b
    let C := {u | ‖u‖ = 1 ∧ W u = X u}
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) →
    0 < W a → W a = X a → 0 < W b → W b = X b →
    (∀ u : ℂ, ‖u‖ = 1 → J u < 0 → W u < X u) →
    ∃ (x' y' z' : ℝ) (c : ℂ),
      let Y (u : ℂ) := x' + y' * u.re + z' * u.im
      let D := {u | ‖u‖ = 1 ∧ W u = Y u}
      (∀ u : ℂ, ‖u‖ = 1 → W u ≤ Y u) ∧ c ∈ D ∧ J c < 0 ∧
      (∀ u ∈ D, J u ≤ 0) ∧ convexHull ℝ C ∩ convexHull ℝ D = segment ℝ a b ∧
      ∀ d e f : ℝ,
        let Z (u : ℂ) := d + e * u.re + f * u.im
        (∀ u : ℂ, ‖u‖ = 1 → W u ≤ Z u) →
        W a = Z a → W b = Z b →
        (∃ w : ℂ, ‖w‖ = 1 ∧ J w < 0 ∧ W w = Z w) →
        ∀ u : ℂ, Y u = Z u := by
  intro W X J C hX hWa hA hWb hB hStrict
  obtain ⟨t,c,ht,hc,hSign,hC,hF,hMax⟩ :=
    actual_origin_opposite_contact_plane Γ P p hp hP a b ha hb hab x y z
      hX hWa hA hWb hB hStrict
  let x' := x + t * J 0
  let y' := y - t * (b.im - a.im)
  let z' := z + t * (b.re - a.re)
  let Y (u : ℂ) := x' + y' * u.re + z' * u.im
  let D := {u | ‖u‖ = 1 ∧ W u = Y u}
  have hY (u : ℂ) : Y u = X u + t * J u := by
    simp only [Y,X,x',y',z',J,orient,cross,Complex.sub_re,Complex.sub_im,
      Complex.zero_re,Complex.zero_im]
    ring
  have hYMaj (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ Y u := by rw [hY]; exact hF u hu
  have hLineA : J a = 0 := orient_self_left _ _
  have hLineB : J b = 0 := orient_self_right _ _
  have hYa : W a = Y a := by rw [hY,hLineA,mul_zero,add_zero]; exact hA
  have hYb : W b = Y b := by rw [hY,hLineB,mul_zero,add_zero]; exact hB
  have hCD : C ∩ D = ({a,b} : Set ℂ) := by
    ext u
    constructor
    · rintro ⟨⟨hu,hcX⟩,⟨_,hcY⟩⟩
      change W u = Y u at hcY
      rw [hY] at hcY
      have hZero : t * J u = 0 := by linarith only [hcX,hcY]
      have hJ : J u = 0 := (mul_eq_zero.mp hZero).resolve_left ht.ne'
      exact mem_insert_iff.mpr (originKlein_ideal_point_on_line ha hb hu hab hJ)
    · intro hu
      rcases mem_insert_iff.mp hu with h | h
      · subst u
        exact ⟨⟨ha,hA⟩,⟨ha,hYa⟩⟩
      · have he : u = b := h
        subst u
        exact ⟨⟨hb,hB⟩,⟨hb,hYb⟩⟩
  have hSide (u : ℂ) (hu : u ∈ D) : J u ≤ 0 := by
    have hU := hX u hu.1
    have he : W u = Y u := hu.2
    rw [hY] at he
    have hNJ : t * J u ≤ 0 := by linarith only [he,hU]
    exact nonpos_of_mul_nonpos_right hNJ ht
  have hInter : convexHull ℝ C ∩ convexHull ℝ D = segment ℝ a b := by
    rw [show convexHull ℝ C ∩ convexHull ℝ D = convexHull ℝ (C ∩ D) from
      actual_origin_boundary_contact_hulls_inter W x y z x' y' z' hX hYMaj,hCD,convexHull_pair]
  have hcD : c ∈ D := ⟨hc,hC.trans (hY c).symm⟩
  refine ⟨x',y',z',c,hYMaj,hcD,hSign,hSide,hInter,?_⟩
  intro d e f Z hZ hZa hZb hNew u
  have haZ : (d-x) + (e-y)*a.re + (f-z)*a.im = 0 := by linarith only [hZa,hA]
  have hbZ : (d-x) + (e-y)*b.re + (f-z)*b.im = 0 := by linarith only [hZb,hB]
  obtain ⟨s,hs⟩ := actual_origin_affine_difference_on_side a b hab (d-x) (e-y) (f-z) haZ hbZ
  have hZeq (w : ℂ) : Z w = X w + s * J w := by
    have hw := hs w
    change d + e * w.re + f * w.im = (x + y * w.re + z * w.im) + s * orient a b w
    linarith only [hw]
  have hsF (w : ℂ) (hw : ‖w‖ = 1) : W w ≤ X w + s * J w := by rw [←hZeq]; exact hZ w hw
  have hst : s ≤ t := hMax s hsF
  obtain ⟨w,hw,hwo,hEq⟩ := hNew
  have htW := hF w hw
  rw [hZeq w] at hEq
  have hsW : s * J w ≤ t * J w := by linarith only [htW,hEq]
  have hts : t ≤ s := le_of_not_gt fun h => hsW.not_gt (mul_lt_mul_of_neg_right h hwo)
  change Y u = Z u
  rw [hY,hZeq,hst.antisymm hts]

end WP.V5.Brownian.BC
