import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafCommonTwistFibre
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafLabelledTwistMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FibrewiseCoordinateVolume

/-! On the actual image in one shared FN chart, the signed inverse
crossing trace preserves Lebesgue measure on every physical twist fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.Local.CoreMarking WP.V5.BoundaryRelabelProposal

private abbrev cuffIndex : Fin (pantsDimension 0 4) := ⟨0,by decide⟩

/-- The two scalar coordinates of the actual one-cuff FN space. -/
def bcTwoLeafFlatFN (z : PositiveFNDomain 0 4) : ℝ × ℝ :=
  (z.val.1 cuffIndex,z.val.2 cuffIndex)

private theorem bc_two_leaf_flat_fn_injective : Injective bcTwoLeafFlatFN := by
  let _ : Subsingleton (Fin (pantsDimension 0 4)) := by
    change Subsingleton (Fin 1)
    infer_instance
  intro z z' h
  apply Subtype.ext
  apply Prod.ext <;> funext j
  · have hj : j = cuffIndex := Subsingleton.elim _ _
    subst j
    exact congrArg Prod.fst h
  · have hj : j = cuffIndex := Subsingleton.elim _ _
    subst j
    exact congrArg Prod.snd h

private theorem bc_two_leaf_flat_fn_continuous : Continuous bcTwoLeafFlatFN :=
  ((continuous_apply _).comp continuous_subtype_val.fst).prodMk
    ((continuous_apply _).comp continuous_subtype_val.snd)

private theorem bc_two_leaf_length_twist_branch_injective :
    InjOn bcTwoLeafLengthTwist actualBCTwoLeafOpenCell := by
  intro p hp q hq he
  let z := bcTwoLeafTracePair (bcAngleLogLambdaRatios p)
  let z' := bcTwoLeafTracePair (bcAngleLogLambdaRatios q)
  have hz₁ : 4 < z.1 := bc_two_leaf_trace_pair_first_gt_four _
  have hz₁' : 4 < z'.1 := bc_two_leaf_trace_pair_first_gt_four _
  have hz₂ : 1 < bcTwistTraceArgument z := actual_bc_two_leaf_twist_argument_gt_one p hp
  have hz₂' : 1 < bcTwistTraceArgument z' := actual_bc_two_leaf_twist_argument_gt_one q hq
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change 2 * Real.arcosh ((z.1 - 2)/2) = 2 * Real.arcosh ((z'.1 - 2)/2) at h₁
  change -Real.arcosh (bcTwistTraceArgument z) = -Real.arcosh (bcTwistTraceArgument z') at h₂
  have h₁' : Real.arcosh ((z.1 - 2)/2) = Real.arcosh ((z'.1 - 2)/2) := by linarith
  have hArg := congrArg Real.cosh h₁'
  rw [Real.cosh_arcosh (by linarith),Real.cosh_arcosh (by linarith)] at hArg
  have hX : z.1 = z'.1 := by linarith
  have hArg' := congrArg Real.cosh (neg_inj.mp h₂)
  rw [Real.cosh_arcosh hz₂.le,Real.cosh_arcosh hz₂'.le] at hArg'
  unfold bcTwistTraceArgument at hArg'
  rw [←hX] at hArg'
  have hk : bcTwistTraceScale z.1 ≠ 0 :=
    (div_pos (sub_pos.mpr hz₁) (mul_pos zero_lt_two (by linarith))).ne'
  have hY := mul_left_cancel₀ hk (sub_left_inj.mp hArg')
  exact actual_bc_angle_log_ratios_injOn hp hq
    (bc_two_leaf_trace_pair_injOn (actual_bc_two_leaf_log_ratios_branch p hp)
      (actual_bc_two_leaf_log_ratios_branch q hq) (Prod.ext hX hY))

private theorem bc_two_leaf_open_cell_isOpen : IsOpen actualBCTwoLeafOpenCell :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

/-- View all original angles in the scalar coordinates of the same
actual marked FN chart. -/
def bcTwoLeafCommonFNImage (hClassical : ClassicalOrientedFiniteEndsMarking)
    (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    {E : ReferencePants (actualBCTwoLeafCofinite p R) R.cusps.peripheral 0}
    (F : ClassicalFNCoordinates E)
    (S : ∀ q : actualBCTwoLeafOpenCell, FiniteRealization (actualBCTwoLeafTree q.1))
    (q : actualBCTwoLeafOpenCell) : ℝ × ℝ :=
  bcTwoLeafFlatFN (F.chart (toMarkedClass (bcTwoLeafVaryingMarked hClassical p q.1 hp q.2 R (S q))))

theorem measurableEmbedding_bc_two_leaf_common_fn_image
    (hClassical : ClassicalOrientedFiniteEndsMarking)
    (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p))
    {E : ReferencePants (actualBCTwoLeafCofinite p R) R.cusps.peripheral 0}
    (F : ClassicalFNCoordinates E)
    (S : ∀ q : actualBCTwoLeafOpenCell, FiniteRealization (actualBCTwoLeafTree q.1)) :
    MeasurableEmbedding (bcTwoLeafCommonFNImage hClassical p hp R F S) := by
  let _ : PolishSpace actualBCTwoLeafOpenCell := bc_two_leaf_open_cell_isOpen.polishSpace
  apply (bc_two_leaf_flat_fn_continuous.comp (F.chart.continuous.comp
    (continuous_actual_bc_two_leaf_common_marked_class hClassical p hp R S))).measurableEmbedding
  intro q q' h
  exact Subtype.ext (actual_bc_two_leaf_common_marked_parameters_injective hClassical p q.1 q'.1
    hp q.2 q'.2 R (S q) (S q') (F.chart.injective (bc_two_leaf_flat_fn_injective h)))

set_option maxHeartbeats 1750000 in
-- The fibre derivative is read from exact scalar FN coordinates at a dependent marked class.
/-- The original Brownian image in a single genuine marked FN chart has
the same restricted Lebesgue measure in signed inverse trace coordinates. -/
theorem exists_actual_bc_two_leaf_common_fn_chart_measure
    (hClassical : ClassicalOrientedFiniteEndsMarking) (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p)) :
    ∃ E : ReferencePants (actualBCTwoLeafCofinite p R) R.cusps.peripheral 0,
      ∀ (F : ClassicalFNCoordinates E)
        (S : ∀ q : actualBCTwoLeafOpenCell, FiniteRealization (actualBCTwoLeafTree q.1)),
        let C := bcTwoLeafCommonFNImage hClassical p hp R F S
        ∃ W : (ℝ × ℝ) → (ℝ × ℝ), Measurable W ∧
          (∀ q, W (C q) = bcTwoLeafLengthTwist q.1) ∧
          ((volume : Measure (ℝ × ℝ)).restrict (range C)).map W =
            volume.restrict (bcTwoLeafLengthTwist '' actualBCTwoLeafOpenCell) := by
  obtain ⟨E,η,hη,_,hCal⟩ := exists_actual_bc_two_leaf_common_twist_calibration hClassical p hp R
  refine ⟨E,?_⟩
  intro F S C
  let ξ (q : actualBCTwoLeafOpenCell) :=
    F.chart (toMarkedClass (bcTwoLeafVaryingMarked hClassical p q.1 hp q.2 R (S q)))
  let P := R.cusps.peripheral
  let w := bcTwoLeafBasedFold p R 0 * bcTwoLeafBasedFold p R 2
  let τ (z : PositiveFNDomain 0 4) (s : ℝ) :=
    -Real.arcosh (bcTwistTraceScale (2 + 2 * Real.cosh (z.val.1 cuffIndex / 2)) *
      bcMarkedPhysicalShiftedTrace P w
        (F.chart.symm (borderedFNTwistCoordinate cuffIndex z s)) - 1)
  let g (q : actualBCTwoLeafOpenCell) := bcTwoLeafLengthTwist q.1
  have hRead (q : actualBCTwoLeafOpenCell) :
      ((C q).1,τ (ξ q) 0) = g q ∧ HasDerivAt (τ (ξ q)) η 0 := hCal F q.1 q.2 (S q)
  let U := range C
  let V := bcTwoLeafLengthTwist '' actualBCTwoLeafOpenCell
  have hC : MeasurableEmbedding C :=
    measurableEmbedding_bc_two_leaf_common_fn_image hClassical p hp R F S
  have hU : MeasurableSet U := hC.measurableSet_range
  have hV : MeasurableSet V := bc_two_leaf_open_cell_isOpen.measurableSet.image_of_measurable_injOn
    measurable_bc_two_leaf_length_twist bc_two_leaf_length_twist_branch_injective
  let f : ℝ × ℝ → ℝ := Function.extend C (fun q => (g q).2) (fun _ => 0)
  have hf : Measurable f := hC.measurable_extend
    (measurable_snd.comp (measurable_bc_two_leaf_length_twist.comp measurable_subtype_coe))
    measurable_const
  let W (z : ℝ × ℝ) := (z.1,f z)
  have hWm : Measurable W := measurable_fst.prodMk hf
  have hW (q : actualBCTwoLeafOpenCell) : W (C q) = g q := by
    apply Prod.ext
    · have hFirst := congrArg (fun z : ℝ × ℝ => z.1) (hRead q).1
      exact hFirst
    · change f (C q) = (g q).2
      exact hC.injective.extend_apply _ _ q
  refine ⟨W,hWm,hW,?_⟩
  have hImage : W '' U = V := by
    ext z
    constructor
    · rintro ⟨_,⟨q,rfl⟩,rfl⟩
      exact ⟨q.1,q.2,(hW q).symm⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨C ⟨q,hq⟩,⟨⟨q,hq⟩,rfl⟩,hW ⟨q,hq⟩⟩
  have hInject (x : ℝ) : InjOn (fun t => f (x,t)) (Prod.mk x ⁻¹' U) := by
    intro t ht s hs he
    obtain ⟨qt,hqt⟩ := (show (x,t) ∈ U from ht)
    obtain ⟨qs,hqs⟩ := (show (x,s) ∈ U from hs)
    have h : W (C qt) = W (C qs) := by rw [hqt,hqs]; exact Prod.ext rfl he
    rw [hW,hW] at h
    have hq := bc_two_leaf_length_twist_branch_injective qt.2 qs.2 h
    rw [Subtype.ext hq] at hqt
    exact congrArg Prod.snd (hqt.symm.trans hqs)
  have hD (x t : ℝ) (ht : (x,t) ∈ U) :
      HasDerivWithinAt (fun s => f (x,s)) η (Prod.mk x ⁻¹' U) t := by
    have ht' : t ∈ Prod.mk x ⁻¹' U := ht
    obtain ⟨q,hq⟩ := ht
    have hd := (hRead q).2
    have hd' : HasDerivAt (fun s : ℝ => τ (ξ q) (s - t)) η t := by
      have hi : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id t).sub_const t
      have hh := hd.comp_of_eq t hi (sub_self t).symm
      simpa only [mul_one,id_eq,Function.comp_def] using hh
    apply hd'.hasDerivWithinAt.congr_of_mem _ ht'
    intro s hs
    obtain ⟨q',hq'⟩ := (show (x,s) ∈ U from hs)
    have hCoords :
        ξ q' = borderedFNTwistCoordinate cuffIndex (ξ q) (s-t) := by
      apply bc_two_leaf_flat_fn_injective
      change C q' = _
      rw [hq']
      have hx : (ξ q).val.1 cuffIndex = x := congrArg Prod.fst hq
      have hy : (ξ q).val.2 cuffIndex = t := congrArg Prod.snd hq
      change (x,s) =
        ((ξ q).val.1 cuffIndex,(ξ q).val.2 cuffIndex + if cuffIndex = cuffIndex then s-t else 0)
      rw [hx,hy,ite_eq_left rfl]
      congr 1
      ring
    have hLen : (ξ q').val.1 cuffIndex = (ξ q).val.1 cuffIndex := by rw [hCoords]; rfl
    have hCoord₀ : borderedFNTwistCoordinate cuffIndex (ξ q') 0 = ξ q' := by
      apply bc_two_leaf_flat_fn_injective
      simp [bcTwoLeafFlatFN,borderedFNTwistCoordinate]
    have hτ : τ (ξ q') 0 = τ (ξ q) (s-t) := by
      unfold τ
      rw [hLen,hCoord₀,←hCoords]
    have h₀ := congrArg Prod.snd (hRead q').1
    have hF := congrArg Prod.snd (hW q')
    change f (C q') = (g q').2 at hF
    rw [hq',←h₀,hτ] at hF
    exact hF
  have h := map_fibrewise_coordinate_density (volume : Measure ℝ)
    (fun x t => f (x,t)) (fun _ _ => η) U V hU hV hImage hWm measurable_const hD hInject
  have hAbs : ENNReal.ofReal |η| = 1 := by rcases hη with rfl | rfl <;> norm_num
  simp only [hAbs] at h
  change (((volume : Measure (ℝ × ℝ)).restrict U).withDensity (1 : (ℝ × ℝ) → ℝ≥0∞)).map W =
      volume.restrict V at h
  rwa [withDensity_one] at h

set_option maxHeartbeats 1000000 in
-- The restriction to the actual measured chart uses both original measurable embeddings.
/-- The original two-leaf angle volume becomes exactly half ordinary
Lebesgue measure on its image in the genuine marked FN chart. -/
theorem exists_actual_bc_two_leaf_common_fn_angle_pushforward
    (hClassical : ClassicalOrientedFiniteEndsMarking) (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (R : FiniteRealization (actualBCTwoLeafTree p)) :
    ∃ E : ReferencePants (actualBCTwoLeafCofinite p R) R.cusps.peripheral 0,
      ∀ (F : ClassicalFNCoordinates E)
        (S : ∀ q : actualBCTwoLeafOpenCell, FiniteRealization (actualBCTwoLeafTree q.1)),
        let C := bcTwoLeafCommonFNImage hClassical p hp R F S
        (((volume : Measure (ℝ × ℝ)).comap (Subtype.val : actualBCTwoLeafOpenCell → ℝ × ℝ)).map C) =
          ((2 : ℝ≥0∞)⁻¹) • volume.restrict (range C) := by
  obtain ⟨E,hE⟩ := exists_actual_bc_two_leaf_common_fn_chart_measure hClassical p hp R
  refine ⟨E,?_⟩
  intro F S C
  obtain ⟨W,hWm,hW,hPush⟩ := hE F S
  let μ := (volume : Measure (ℝ × ℝ)).comap (Subtype.val : actualBCTwoLeafOpenCell → ℝ × ℝ)
  let U := range C
  let ν := (volume : Measure (ℝ × ℝ)).restrict U
  have hC : MeasurableEmbedding C :=
    measurableEmbedding_bc_two_leaf_common_fn_image hClassical p hp R F S
  have hComp : W ∘ C = bcTwoLeafLengthTwist ∘ Subtype.val := funext hW
  have hMeasure : (μ.map C).map W = (((2 : ℝ≥0∞)⁻¹) • ν).map W := by
    rw [Measure.map_map hWm hC.measurable,hComp]
    have hMap : μ.map (Subtype.val : actualBCTwoLeafOpenCell → ℝ × ℝ) =
        (volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell :=
      map_comap_subtype_coe bc_two_leaf_open_cell_isOpen.measurableSet volume
    rw [←Measure.map_map measurable_bc_two_leaf_length_twist measurable_subtype_coe,hMap,
      actual_bc_two_leaf_length_twist_pushforward,Measure.map_smul _ hWm.aemeasurable]
    change _ = ((2 : ℝ≥0∞)⁻¹) • ((volume : Measure (ℝ × ℝ)).restrict (range C)).map W
    rw [hPush]
  have hWi : InjOn W U := by
    rintro x ⟨q,rfl⟩ y ⟨q',rfl⟩ h
    rw [hW,hW] at h
    exact congrArg C (Subtype.ext (bc_two_leaf_length_twist_branch_injective q.2 q'.2 h))
  change μ.map C = ((2 : ℝ≥0∞)⁻¹) • ν
  apply Measure.ext
  intro A hA
  let B := W '' (A ∩ U)
  have hB : MeasurableSet B := (hA.inter hC.measurableSet_range).image_of_measurable_injOn hWm
    (hWi.mono inter_subset_right)
  have hPre : W ⁻¹' B ∩ U = A ∩ U := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      exact ⟨(hWi hy.2 hx he) ▸ hy.1,hx⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨⟨x,⟨hx,hx'⟩,rfl⟩,hx'⟩
  have hPre' : C ⁻¹' (W ⁻¹' B) = C ⁻¹' A := by
    ext q
    have hq : C q ∈ U := ⟨q,rfl⟩
    change C q ∈ W ⁻¹' B ↔ C q ∈ A
    constructor
    · intro h
      have hh : C q ∈ W ⁻¹' B ∩ U := ⟨h,hq⟩
      rw [hPre] at hh
      exact hh.1
    · intro h
      have hh : C q ∈ A ∩ U := ⟨h,hq⟩
      rw [←hPre] at hh
      exact hh.1
  have hEq := congrArg (fun η : Measure (ℝ × ℝ) => η B) hMeasure
  rw [Measure.map_apply hWm hB,Measure.map_apply hWm hB,
    Measure.map_apply hC.measurable (hWm hB),hPre',
    Measure.smul_apply,Measure.restrict_apply (hWm hB),hPre] at hEq
  rw [Measure.map_apply hC.measurable hA,Measure.smul_apply,Measure.restrict_apply hA]
  exact hEq

end WP.V5.Brownian.BC.FiniteForestGeometry
