import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualEdgeEndpointCharts
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinActionRibbonExtension
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinEdgeCoordinates
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualAffineRailDifferential

/-! The two actual vertex rails are joined into continuous strips in the
same original full-edge sheet. At each end they agree literally with the
original local vertex formulas after the one real deck change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet

/-- The longitudinal coordinates of an actual vertex lift continue along
the whole marked oriented geodesic, using its original ray. -/
theorem ActualVertexRailChart.extended_ray {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
    {p : OrbitSurface Γ} {a : DartAt N p → ℝ}
    (C : ActualVertexRailChart N R p a) (i : Fin C.n) (t : ℝ) (ht : 0 ≤ t) :
    let u := kleinRayCoordinate (klein C.center) (a (C.dart i)) (klein (C.lift i t))
    0 ≤ u ∧ (0 < u ↔ 0 < t) ∧ klein (C.lift i t) = klein C.center + u • unitRay (a (C.dart i)) := by
  have hL : 0 < C.length := C.radius_pos.trans_le C.radius_le
  let T : Icc (0 : ℝ) C.length := ⟨C.length,hL.le,le_rfl⟩
  let q := (C.parameter i T).val * ‖klein (C.lift i C.length) - klein C.center‖
  have hQ : 0 ≤ q := mul_nonneg (C.parameter i T).property.1 (norm_nonneg _)
  have hDir : klein (C.lift i C.length) - klein (C.lift i 0) = q • unitRay (a (C.dart i)) := by
    rw [C.lift_zero,C.ray i T]
    abel
  have h := klein_lift_eq_extended_positive_dart_ray_of_direction
    (C.lift i) (C.lift_isometry i) C.length hL (a (C.dart i)) q hQ hDir t ht
  simpa only [C.lift_zero] using h

/-- The assigned signed radius is positive on the right of the directed
edge and negative on its left in the common oriented edge frame. -/
def dartSignedRadius (right : Bool) (r : ℝ) : ℝ :=
  if right then r else -r

private theorem dartSignedRadius_continuous (right : Bool) : Continuous (dartSignedRadius right) := by
  cases right
  · exact continuous_neg
  · exact continuous_id

/-- Continuous blending in the actual common full-edge lift. The marked
beginning and end germs have exact original quotient charts and collars. -/
theorem exists_actual_edge_rails_with_interior_affine_charts {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N) (e : N.Edge)
    (a : DartAt N (dartStart N (e,false)) → ℝ) (b : DartAt N (dartStart N (e,true)) → ℝ)
    (C₀ : ActualVertexRailChart N R (dartStart N (e,false)) a)
    (C₁ : ActualVertexRailChart N R (dartStart N (e,true)) b)
    (i : Fin C₀.n) (j : Fin C₁.n) (γ : Γ)
    (hγ : ∀ t, γ • C₁.lift j ((N.finish e-N.start e)-t) = C₀.lift i t)
    (E : Icc (0 : ℝ) (N.finish e-N.start e) ≃ₜ I)
    (hE : ∀ t, klein (C₀.lift i t.val) = klein C₀.center +
      (E t).val • (klein (C₀.lift i (N.finish e-N.start e)) - klein C₀.center)) :
    ∃ (F : Bool → C(ℝ × ℝ,ℂ)) (J : ℂ ≃ₜ (ℝ × ℝ)),
      (∃ hAB : klein C₀.center ≠ klein (C₀.lift i (N.finish e-N.start e)),
        J = kleinOrientedEdgeFrame (klein C₀.center)
          (klein (C₀.lift i (N.finish e-N.start e))) hAB) ∧
      (∀ t, J (klein (C₀.lift i t.val)) = ((E t).val,0)) ∧
      (∀ side t, F side ((E t).val,0) = klein (C₀.lift i t.val)) ∧
      (∀ side, ∀ᶠ q in 𝓝 ((0 : ℝ),(0 : ℝ)),
        ∀ t, (E t).val = q.1 →
          F side q = C₀.railPoint i (!side)
            (kleinRayCoordinate (klein C₀.center) (a (C₀.dart i)) (klein (C₀.lift i t.val)))
            (dartSignedRadius side q.2)) ∧
      (∀ side, ∀ᶠ q in 𝓝 ((1 : ℝ),(0 : ℝ)),
        ∀ t, (E t).val = q.1 →
          F side q = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
            (C₁.railPoint j side
              (kleinRayCoordinate (klein C₁.center) (b (C₁.dart j))
                (klein (C₁.lift j ((N.finish e-N.start e)-t.val))))
              (dartSignedRadius side q.2))) ∧
      ∀ (side : Bool) (s : I), 0 < s.val → s.val < 1 →
        ∃ (K : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
          (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
          (s.val,0) ∈ K.source ∧
          (K : (ℝ × ℝ) → ℝ × ℝ) =ᶠ[𝓝 (s.val,(0 : ℝ))] (fun q => J (F side q)) ∧
          HasStrictFDerivAt (fun q => J (F side q)) M (s.val,0) ∧ 0 < (M (0,1)).2 := by
  let D := N.finish e-N.start e
  let A := klein C₀.center
  let B := klein (C₀.lift i D)
  have hD : 0 < D := sub_pos.mpr (N.interval_pos e)
  have hAB : A ≠ B := by
    intro he
    have he' : C₀.lift i 0 = C₀.lift i D := by rw [C₀.lift_zero]; exact klein_injective he
    exact hD.ne' ((C₀.lift_isometry i).injective he').symm
  let frame := kleinOrientedEdgeFrame A B hAB
  let line (s : ℝ) := A + s • (B - A)
  have hLine : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hLineE (t : Icc (0 : ℝ) D) : line (E t).val = klein (C₀.lift i t.val) := (hE t).symm
  let S₀ (t : Icc (0 : ℝ) D) := klein (C₀.lift i t.val)
  let S₁ (t : Icc (0 : ℝ) D) := klein (C₁.lift j (D-t.val))
  have hS₀ : Continuous S₀ := continuous_klein.comp
    ((C₀.lift_isometry i).continuous.comp continuous_subtype_val)
  have hS₁ : Continuous S₁ := continuous_klein.comp
    ((C₁.lift_isometry j).continuous.comp (continuous_const.sub continuous_subtype_val))
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
  let gInv := Matrix.SpecialLinearGroup.mapGL ℝ (γ⁻¹ : SL(2, ℝ))
  have hRange₀ : IsCompact (range S₀) := isCompact_range hS₀
  have hRange₁ : IsCompact (range S₁) := isCompact_range hS₁
  obtain ⟨G,U,hU,hUG,hG⟩ := exists_continuous_klein_action_along_compact g (range S₁) hRange₁
    (by rintro _ ⟨t,rfl⟩; simpa [S₁] using klein_norm_lt_one (C₁.lift j (D-t.val)))
  obtain ⟨H,V,hV,hVH,hH⟩ := exists_continuous_klein_action_along_compact gInv (range S₀) hRange₀
    (by rintro _ ⟨t,rfl⟩; simpa [S₀] using klein_norm_lt_one (C₀.lift i t.val))
  have hG' (t : Icc (0 : ℝ) D) : G (S₁ t) = S₀ t := by
    rw [hG (hUG (mem_range_self t))]
    change kleinAction g (klein (C₁.lift j (D-t.val))) = klein (C₀.lift i t.val)
    rw [kleinAction_klein]
    change klein (γ • C₁.lift j (D-t.val)) = _
    rw [hγ]
  have hH' (t : Icc (0 : ℝ) D) : H (S₀ t) = S₁ t := by
    rw [hH (hVH (mem_range_self t))]
    change kleinAction gInv (klein (C₀.lift i t.val)) = klein (C₁.lift j (D-t.val))
    rw [kleinAction_klein]
    change klein (γ⁻¹ • C₀.lift i t.val) = _
    rw [←hγ t.val,inv_smul_smul]
  let leftCoord (s : ℝ) := kleinRayCoordinate A (a (C₀.dart i)) (line s)
  let rightCoord (s : ℝ) := kleinRayCoordinate (klein C₁.center) (b (C₁.dart j)) (H (line s))
  have hLeftCoord : Continuous leftCoord := by
    unfold leftCoord kleinRayCoordinate
    exact Complex.continuous_re.comp ((hLine.sub continuous_const).div_const _)
  have hRightCoord : Continuous rightCoord := by
    unfold rightCoord kleinRayCoordinate
    exact Complex.continuous_re.comp (((H.continuous.comp hLine).sub continuous_const).div_const _)
  let l (side : Bool) (p : ℝ × ℝ) := frame (C₀.railPoint i (!side) (leftCoord p.1)
    (dartSignedRadius side p.2))
  let r (side : Bool) (p : ℝ × ℝ) := frame (G (C₁.railPoint j side (rightCoord p.1)
    (dartSignedRadius side p.2)))
  have hLeft (side : Bool) : Continuous (l side) :=
    frame.continuous.comp (continuous_const.add ((C₀.model.continuous i (!side)).comp
      ((hLeftCoord.comp continuous_fst).prodMk ((dartSignedRadius_continuous side).comp continuous_snd))))
  let rightRaw (side : Bool) (p : ℝ × ℝ) := C₁.railPoint j side (rightCoord p.1)
    (dartSignedRadius side p.2)
  have hRightRaw (side : Bool) : Continuous (rightRaw side) :=
    continuous_const.add ((C₁.model.continuous j side).comp
      ((hRightCoord.comp continuous_fst).prodMk ((dartSignedRadius_continuous side).comp continuous_snd)))
  have hRight (side : Bool) : Continuous (r side) :=
    frame.continuous.comp (G.continuous.comp (hRightRaw side))
  let F (side : Bool) : C(ℝ × ℝ,ℂ) :=
    ⟨frame.symm ∘ smoothDartRibbonBlend (l side) (r side) (1/3) (2/3),
      frame.symm.continuous.comp
        (smoothDartRibbonBlend_continuous _ _ (hLeft side) (hRight side) _ _)⟩
  have hSignedZero (side : Bool) : dartSignedRadius side 0 = 0 := by cases side <;> simp [dartSignedRadius]
  have hLeftFloor (side : Bool) (t : Icc (0 : ℝ) D) :
      l side ((E t).val,0) = ((E t).val,0) := by
    have h := C₀.extended_ray i t.val t.property.1
    change 0 ≤ kleinRayCoordinate A (a (C₀.dart i)) (S₀ t) ∧ _ at h
    have he : C₀.railPoint i (!side) (leftCoord (E t).val) (dartSignedRadius side 0) = S₀ t := by
      unfold leftCoord
      rw [hLineE,hSignedZero,ActualVertexRailChart.railPoint,C₀.model.floor _ _ _ h.1]
      exact h.2.2.symm
    change frame _ = _
    rw [he]
    change frame (klein (C₀.lift i t.val)) = _
    rw [←hLineE]
    exact kleinOrientedEdgeFrame_apply_floor _ _ _ _
  have hRightRawFloor (side : Bool) (t : Icc (0 : ℝ) D) :
      rightRaw side ((E t).val,0) = S₁ t := by
    have h := C₁.extended_ray j (D-t.val) (sub_nonneg.mpr t.property.2)
    change 0 ≤ kleinRayCoordinate (klein C₁.center) (b (C₁.dart j)) (S₁ t) ∧ _ at h
    change C₁.railPoint j side (rightCoord (E t).val) (dartSignedRadius side 0) = _
    unfold rightCoord
    rw [hLineE,show klein (C₀.lift i t.val) = S₀ t from rfl,hH',hSignedZero,
      ActualVertexRailChart.railPoint,C₁.model.floor _ _ _ h.1]
    exact h.2.2.symm
  have hRightFloor (side : Bool) (t : Icc (0 : ℝ) D) :
      r side ((E t).val,0) = ((E t).val,0) := by
    change frame (G (rightRaw side ((E t).val,0))) = _
    rw [hRightRawFloor,hG']
    change frame (klein (C₀.lift i t.val)) = _
    rw [←hLineE]
    exact kleinOrientedEdgeFrame_apply_floor _ _ _ _
  have hFrameFloor (t : Icc (0 : ℝ) D) : frame (S₀ t) = ((E t).val,0) := by
    change frame (klein (C₀.lift i t.val)) = _
    rw [←hLineE]
    exact kleinOrientedEdgeFrame_apply_floor _ _ _ _
  refine ⟨F,frame,⟨hAB,rfl⟩,hFrameFloor,?_,?_,?_,?_⟩
  · intro side t
    change frame.symm _ = _
    rw [smoothDartRibbonBlend_floor _ _ _ _ _ (hLeftFloor side t) (hRightFloor side t),←hLineE]
    exact frame.symm_apply_eq.mpr (kleinOrientedEdgeFrame_apply_floor _ _ _ _).symm
  · intro side
    have ht : (0 : ℝ) < (1/3)/2 := by norm_num
    filter_upwards [(continuous_fst.continuousAt : ContinuousAt Prod.fst ((0 : ℝ),(0 : ℝ))).eventually
      (Iio_mem_nhds ht)] with q hq
    intro t ht'
    change frame.symm (smoothDartRibbonBlend (l side) (r side) (1/3) (2/3) q) = _
    rw [show q = (q.1,q.2) from rfl, smoothDartRibbonBlend_eq_left _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) hq.le]
    change frame.symm (frame (C₀.railPoint i (!side) (leftCoord q.1) _)) = _
    rw [frame.symm_apply_apply,←ht']
    unfold leftCoord
    rw [hLineE]
  · intro side
    let t₁ := E.symm 1
    have hT₁ : E t₁ = 1 := E.apply_symm_apply 1
    have hT₁' : (E t₁).val = 1 := congrArg Subtype.val hT₁
    have hMem : rightRaw side (1,0) ∈ U := by
      rw [←hT₁',hRightRawFloor]
      exact hUG (mem_range_self t₁)
    have hNear : ∀ᶠ q in 𝓝 ((1 : ℝ),(0 : ℝ)), rightRaw side q ∈ U :=
      (hRightRaw side).continuousAt.eventually (hU.mem_nhds hMem)
    have hq : (2/3+1)/2 < (1 : ℝ) := by norm_num
    filter_upwards [hNear,(continuous_fst.continuousAt : ContinuousAt Prod.fst ((1 : ℝ),(0 : ℝ))).eventually
      (Ioi_mem_nhds hq)] with q hqU hq'
    intro t ht'
    change frame.symm (smoothDartRibbonBlend (l side) (r side) (1/3) (2/3) q) = _
    rw [show q = (q.1,q.2) from rfl,smoothDartRibbonBlend_eq_right _ _ _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) hq'.le]
    change frame.symm (frame (G (rightRaw side q))) = _
    rw [frame.symm_apply_apply,hG hqU]
    change kleinAction g (C₁.railPoint j side (rightCoord q.1) _) = _
    rw [←ht']
    unfold rightCoord
    rw [hLineE,show klein (C₀.lift i t.val) = S₀ t from rfl,hH']

  · intro side s hs₀ hs₁
    let t := E.symm s
    have hEt : E t = s := E.apply_symm_apply s
    have hEt' : (E t).val = s.val := congrArg Subtype.val hEt
    have hS₀ : S₀ t = line s.val := (hLineE t).symm.trans (congrArg line hEt')
    have ht₀ : 0 < t.val := by
      apply lt_of_le_of_ne t.property.1
      intro he
      have hAt : line s.val = A := by
        rw [←hS₀]
        change klein (C₀.lift i t.val) = _
        rw [←he,C₀.lift_zero]
      have h := kleinOrientedEdgeFrame_apply_floor A B hAB s.val
      change frame (line s.val) = _ at h
      rw [hAt] at h
      have h₀ : frame A = ((0 : ℝ),(0 : ℝ)) := by
        simpa only [zero_smul,add_zero] using kleinOrientedEdgeFrame_apply_floor A B hAB 0
      rw [h₀] at h
      exact hs₀.ne' (congrArg Prod.fst h).symm
    have ht₁ : t.val < D := by
      apply lt_of_le_of_ne t.property.2
      intro he
      have hAt : line s.val = B := by
        rw [←hS₀]
        change klein (C₀.lift i t.val) = _
        rw [he]
      have h := kleinOrientedEdgeFrame_apply_floor A B hAB s.val
      change frame (line s.val) = _ at h
      rw [hAt] at h
      have h₁ : frame B = ((1 : ℝ),(0 : ℝ)) := by
        have hh : line 1 = B := by unfold line; rw [one_smul]; abel
        rw [←hh]
        exact kleinOrientedEdgeFrame_apply_floor A B hAB 1
      rw [h₁] at h
      exact hs₁.ne (congrArg Prod.fst h).symm
    have hLineSmooth : ContDiff ℝ 1 line := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hLeftSmooth : ContDiff ℝ 1 leftCoord :=
      (kleinRayCoordinate_contDiff A (a (C₀.dart i))).comp hLineSmooth
    have hPosLeft : 0 < leftCoord s.val := by
      change 0 < kleinRayCoordinate A (a (C₀.dart i)) (line s.val)
      rw [←hS₀]
      exact (C₀.extended_ray i t.val ht₀.le).2.1.mpr ht₀
    let c := kleinRayCoordinate A (a (C₀.dart i)) B
    have hC : 0 < c := (C₀.extended_ray i D hD.le).2.1.mpr hD
    have hDir : B - A = c • unitRay (a (C₀.dart i)) := by
      have he := (C₀.extended_ray i D hD.le).2.2
      change B = A + c • _ at he
      rw [he]
      abel
    have hLeftD : ∃ M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
        HasStrictFDerivAt (l side) M (s.val,0) ∧ 0 < (M (0,1)).2 :=
      exists_actual_initial_rail_differential C₀ i side B hAB c hC hDir leftCoord s.val _
        (hLeftSmooth.contDiffAt.hasStrictDerivAt (by norm_num)) hPosLeft
    have hRightEq : rightCoord s.val =
        kleinRayCoordinate (klein C₁.center) (b (C₁.dart j)) (S₁ t) := by
      unfold rightCoord
      rw [←hS₀,hH']
    have hTr : 0 < D-t.val := sub_pos.mpr ht₁
    have hPosRight : 0 < rightCoord s.val := by
      rw [hRightEq]
      exact (C₁.extended_ray j (D-t.val) hTr.le).2.1.mpr hTr
    have hHNear : (H : ℂ → ℂ) =ᶠ[𝓝 (line s.val)] kleinAction gInv := by
      filter_upwards [hV.mem_nhds (hS₀ ▸ hVH (mem_range_self t))] with z hz
      exact hH hz
    have hNorm : ‖line s.val‖ < 1 := by rw [←hS₀]; exact klein_norm_lt_one _
    have hHDeriv := (hasStrictFDerivAt_actual_kleinAction gInv (line s.val) hNorm).congr_of_eventuallyEq
      hHNear.symm
    have hLineDeriv := (hLineSmooth.contDiffAt (x := s.val)).hasStrictFDerivAt (by norm_num)
    have hRightCoordDeriv : ∃ d : ℝ, HasStrictDerivAt rightCoord d s.val := by
      have hRay := ((kleinRayCoordinate_contDiff (klein C₁.center) (b (C₁.dart j))).contDiffAt
        (x := H (line s.val))).hasStrictFDerivAt (by norm_num)
      exact ⟨_,(hRay.comp s.val (hHDeriv.comp s.val hLineDeriv)).hasStrictDerivAt⟩
    obtain ⟨d,hd⟩ := hRightCoordDeriv
    let z := C₁.lift j (D-t.val)
    have hZ : klein (γ • z) = line s.val := by
      change klein (γ • C₁.lift j (D-t.val)) = _
      rw [hγ]
      exact hS₀
    have hEnd : klein (γ • C₁.center) = B := by
      have hEnd := hγ D
      change γ • C₁.lift j (D-D) = C₀.lift i D at hEnd
      rw [sub_self,C₁.lift_zero] at hEnd
      exact congrArg klein hEnd
    have hRightDir : klein z - klein C₁.center = rightCoord s.val • unitRay (b (C₁.dart j)) := by
      rw [hRightEq]
      have he := (C₁.extended_ray j (D-t.val) hTr.le).2.2
      change klein z = klein C₁.center + _ at he
      rw [he]
      abel
    have hGNear : (G : ℂ → ℂ) =ᶠ[𝓝 (klein z)] kleinAction g := by
      filter_upwards [hU.mem_nhds (hUG (mem_range_self t))] with w hw
      exact hG hw
    have hRightD : ∃ M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
        HasStrictFDerivAt (r side) M (s.val,0) ∧ 0 < (M (0,1)).2 :=
      exists_actual_terminal_rail_differential C₁ j side γ A B hAB s.val hs₁ z hZ hEnd
        rightCoord d hd hPosRight hRightDir G hGNear
    have hLF : (fun w : ℝ => l side (w,0)) =ᶠ[𝓝 s.val] fun w => (w,(0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hs₀ hs₁] with w hw
      let v : I := ⟨w,hw.1.le,hw.2.le⟩
      have hv : (E (E.symm v)).val = w := congrArg Subtype.val (E.apply_symm_apply v)
      simpa only [hv] using hLeftFloor side (E.symm v)
    have hRF : (fun w : ℝ => r side (w,0)) =ᶠ[𝓝 s.val] fun w => (w,(0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hs₀ hs₁] with w hw
      let v : I := ⟨w,hw.1.le,hw.2.le⟩
      have hv : (E (E.symm v)).val = w := congrArg Subtype.val (E.apply_symm_apply v)
      simpa only [hv] using hRightFloor side (E.symm v)
    obtain ⟨L,hLD,hLT⟩ := hLeftD
    obtain ⟨M,hMD,hMT⟩ := hRightD
    have hLF₀ : l side (s.val,0) = (s.val,0) := hLF.self_of_nhds
    have hRF₀ : r side (s.val,0) = (s.val,0) := hRF.self_of_nhds
    obtain ⟨K,T,hKS,hK,hD,hP⟩ := smoothDartRibbonBlend_local_chart (l side) (r side) (1/3) (2/3)
      s.val (by norm_num) (by norm_num) (by norm_num)
      (fun _ => ⟨L,hLD,hLF₀,ribbon_rail_differential_longitudinal (l side) s.val L hLD hLF,hLT⟩)
      (fun _ => ⟨M,hMD,hRF₀,ribbon_rail_differential_longitudinal (r side) s.val M hMD hRF,hMT⟩)
    have hF (q : ℝ × ℝ) :
        frame (F side q) = smoothDartRibbonBlend (l side) (r side) (1/3) (2/3) q :=
      frame.apply_symm_apply _
    refine ⟨K,T,hKS,?_,?_,hP⟩
    · filter_upwards [hK] with q hq
      exact hq.trans (hF q).symm
    · exact hD.congr_of_eventuallyEq (Eventually.of_forall fun q => (hF q).symm)


/-- Original marked edge rails and their strict interior charts. -/
theorem exists_actual_edge_rails_with_interior_charts {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N) (e : N.Edge)
    (a : DartAt N (dartStart N (e,false)) → ℝ) (b : DartAt N (dartStart N (e,true)) → ℝ)
    (C₀ : ActualVertexRailChart N R (dartStart N (e,false)) a)
    (C₁ : ActualVertexRailChart N R (dartStart N (e,true)) b)
    (i : Fin C₀.n) (j : Fin C₁.n) (γ : Γ)
    (hγ : ∀ t, γ • C₁.lift j ((N.finish e-N.start e)-t) = C₀.lift i t)
    (E : Icc (0 : ℝ) (N.finish e-N.start e) ≃ₜ I)
    (hE : ∀ t, klein (C₀.lift i t.val) = klein C₀.center +
      (E t).val • (klein (C₀.lift i (N.finish e-N.start e)) - klein C₀.center)) :
    ∃ (F : Bool → C(ℝ × ℝ,ℂ)) (J : ℂ ≃ₜ (ℝ × ℝ)),
      (∀ t, J (klein (C₀.lift i t.val)) = ((E t).val,0)) ∧
      (∀ side t, F side ((E t).val,0) = klein (C₀.lift i t.val)) ∧
      (∀ side, ∀ᶠ q in 𝓝 ((0 : ℝ),(0 : ℝ)),
        ∀ t, (E t).val = q.1 →
          F side q = C₀.railPoint i (!side)
            (kleinRayCoordinate (klein C₀.center) (a (C₀.dart i)) (klein (C₀.lift i t.val)))
            (dartSignedRadius side q.2)) ∧
      (∀ side, ∀ᶠ q in 𝓝 ((1 : ℝ),(0 : ℝ)),
        ∀ t, (E t).val = q.1 →
          F side q = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
            (C₁.railPoint j side
              (kleinRayCoordinate (klein C₁.center) (b (C₁.dart j))
                (klein (C₁.lift j ((N.finish e-N.start e)-t.val))))
              (dartSignedRadius side q.2))) ∧
      ∀ (side : Bool) (s : I), 0 < s.val → s.val < 1 →
        ∃ (K : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
          (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
          (s.val,0) ∈ K.source ∧
          (K : (ℝ × ℝ) → ℝ × ℝ) =ᶠ[𝓝 (s.val,(0 : ℝ))] (fun q => J (F side q)) ∧
          HasStrictFDerivAt (fun q => J (F side q)) M (s.val,0) ∧ 0 < (M (0,1)).2 := by
  obtain ⟨F,J,_,hFloor,hStrip,hInitial,hTerminal,hInterior⟩ :=
    exists_actual_edge_rails_with_interior_affine_charts N R e a b C₀ C₁ i j γ hγ E hE
  exact ⟨F,J,hFloor,hStrip,hInitial,hTerminal,hInterior⟩

theorem exists_actual_continuous_edge_rails {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (R : NetworkRotation N) (e : N.Edge)
    (a : DartAt N (dartStart N (e,false)) → ℝ) (b : DartAt N (dartStart N (e,true)) → ℝ)
    (C₀ : ActualVertexRailChart N R (dartStart N (e,false)) a)
    (C₁ : ActualVertexRailChart N R (dartStart N (e,true)) b)
    (i : Fin C₀.n) (j : Fin C₁.n) (γ : Γ)
    (hγ : ∀ t, γ • C₁.lift j ((N.finish e-N.start e)-t) = C₀.lift i t)
    (E : Icc (0 : ℝ) (N.finish e-N.start e) ≃ₜ I)
    (hE : ∀ t, klein (C₀.lift i t.val) = klein C₀.center +
      (E t).val • (klein (C₀.lift i (N.finish e-N.start e)) - klein C₀.center)) :
    ∃ F : Bool → C(ℝ × ℝ,ℂ),
      (∀ side t, F side ((E t).val,0) = klein (C₀.lift i t.val)) ∧
      (∀ side, ∀ᶠ q in 𝓝 ((0 : ℝ),(0 : ℝ)),
        ∀ t, (E t).val = q.1 →
          F side q = C₀.railPoint i (!side)
            (kleinRayCoordinate (klein C₀.center) (a (C₀.dart i)) (klein (C₀.lift i t.val)))
            (dartSignedRadius side q.2)) ∧
      ∀ side, ∀ᶠ q in 𝓝 ((1 : ℝ),(0 : ℝ)),
        ∀ t, (E t).val = q.1 →
          F side q = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
            (C₁.railPoint j side
              (kleinRayCoordinate (klein C₁.center) (b (C₁.dart j))
                (klein (C₁.lift j ((N.finish e-N.start e)-t.val))))
              (dartSignedRadius side q.2)) := by
  obtain ⟨F,_,_,hf,hl,hr,_⟩ := exists_actual_edge_rails_with_interior_charts N R e a b
    C₀ C₁ i j γ hγ E hE
  exact ⟨F,hf,hl,hr⟩

end WP.V5.Stage1.GeodesicNeighborhood
