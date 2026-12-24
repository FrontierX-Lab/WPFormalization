import Papers.WP.Proof.Geometry.ActualUnitCuspCanonicalProjection

/-! The same old measured ball gives exact masses in the original
projected-area window. The finite old observation sees both the
retained core and the relevant unit-depth swaths. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

variable (Γ Δ : Subgroup SL(2,ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

private theorem old_area_eq_of_matched_ball_sets {o p : ℍ} {r : ℝ}
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hM : ((OrbitSurface.area Γ).comap
      (Subtype.val : AmbientBall Γ (OrbitSurface.projection Γ o) r → OrbitSurface Γ)).map F =
      (OrbitSurface.area Δ).comap (Subtype.val : AmbientBall Δ (OrbitSurface.projection Δ p) r → OrbitSurface Δ))
    (B : Set (OrbitSurface Γ)) (B' : Set (OrbitSurface Δ))
    (hB : B ⊆ closedBall (OrbitSurface.projection Γ o) r)
    (hB' : B' ⊆ closedBall (OrbitSurface.projection Δ p) r)
    (hMB' : MeasurableSet B')
    (hMap : ∀ a : AmbientBall Γ (OrbitSurface.projection Γ o) r, a.val ∈ B ↔ (F a).val ∈ B') :
    OrbitSurface.area Γ B = OrbitSurface.area Δ B' := by
  let i : AmbientBall Γ (OrbitSurface.projection Γ o) r → OrbitSurface Γ := Subtype.val
  let j : AmbientBall Δ (OrbitSurface.projection Δ p) r → OrbitSurface Δ := Subtype.val
  have he : F ⁻¹' (j ⁻¹' B') = i ⁻¹' B := Set.ext fun a => (hMap a).symm
  have hEq := congrArg (fun μ : Measure (AmbientBall Δ (OrbitSurface.projection Δ p) r) =>
    μ (j ⁻¹' B')) hM
  change (((OrbitSurface.area Γ).comap Subtype.val).map F) (j ⁻¹' B') =
    ((OrbitSurface.area Δ).comap Subtype.val) (j ⁻¹' B') at hEq
  rw [Measure.map_apply F.continuous.measurable (hMB'.preimage measurable_subtype_coe),he,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet] at hEq
  have hi : Subtype.val '' (i ⁻¹' B) = B := by
    ext z
    constructor
    · rintro ⟨_,hz,rfl⟩
      exact hz
    · intro hz
      exact ⟨⟨z,hB hz⟩,hz,rfl⟩
  have hj : Subtype.val '' (j ⁻¹' B') = B' := by
    ext z
    constructor
    · rintro ⟨_,hz,rfl⟩
      exact hz
    · intro hz
      exact ⟨⟨z,hB' hz⟩,hz,rfl⟩
  rwa [hi,hj] at hEq

/-- Two original surfaces with the same measured old ball give the
same projected masses for all corresponding Borel subsets of a
smaller ball with a unit margin. -/
theorem actual_unit_projected_window_mass_matching_one_margin :
    ∃ (P : ParabolicCuspClass Γ → SL(2,ℝ)) (P' : ParabolicCuspClass Δ → SL(2,ℝ))
      (T : OrbitSurface Γ → OrbitSurface Γ) (T' : OrbitSurface Δ → OrbitSurface Δ),
      Measurable T ∧ Measurable T' ∧ IsClosed (range T) ∧ IsClosed (range T') ∧
      IsUnitCuspProjector Γ T ∧ IsUnitCuspProjector Δ T' ∧
      Measure.map T (OrbitSurface.area Γ) = (OrbitSurface.area Γ).restrict (range T) +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      Measure.map T' (OrbitSurface.area Δ) = (OrbitSurface.area Δ).restrict (range T') +
        Measure.sum (fun c => physicalHorocycleArclength Δ (P' c) 1 1 (by norm_num)) ∧
      ∀ {o p : ℍ} {R r : ℝ} (_hR : 0 ≤ R) (hr : 0 < r), R+1 ≤ r →
        ∀ (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
            AmbientBall Δ (OrbitSurface.projection Δ p) r),
          F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
            ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le →
          ((OrbitSurface.area Γ).comap
            (Subtype.val : AmbientBall Γ (OrbitSurface.projection Γ o) r → OrbitSurface Γ)).map F =
            (OrbitSurface.area Δ).comap
              (Subtype.val : AmbientBall Δ (OrbitSurface.projection Δ p) r → OrbitSurface Δ) →
          ∀ (B : Set (OrbitSurface Γ)) (B' : Set (OrbitSurface Δ)),
            MeasurableSet B → MeasurableSet B' →
            B ⊆ closedBall (OrbitSurface.projection Γ o) R →
            B' ⊆ closedBall (OrbitSurface.projection Δ p) R →
            (∀ a : AmbientBall Γ (OrbitSurface.projection Γ o) r, a.val ∈ B ↔ (F a).val ∈ B') →
            Measure.map T (OrbitSurface.area Γ) B = Measure.map T' (OrbitSurface.area Δ) B' := by
  let depth : ℝ := 1 / 4
  have hdepth : 0 < depth := by dsimp [depth]; norm_num
  obtain ⟨g,P,T,hClass,hFrame,hT,hVert,hId,hRange,hClosed,hArea,hRead⟩ :=
    actual_complete_unit_cusp_projected_area_readout_at_depth Γ depth hdepth
  obtain ⟨g',P',T',hClass',hFrame',hT',hVert',hId',hRange',hClosed',hArea',hRead'⟩ :=
    actual_complete_unit_cusp_projected_area_readout_at_depth Δ depth hdepth
  have hCT : IsClosed (range T) := by rwa [hRange]
  have hCT' : IsClosed (range T') := by rwa [hRange']
  have hProjector := actual_unit_cusp_projector_spec Γ g P T hClass hFrame hVert hId hRange
  have hProjector' := actual_unit_cusp_projector_spec Δ g' P' T' hClass' hFrame' hVert' hId' hRange'
  refine ⟨P,P',T,T',hT,hT',hCT,hCT',hProjector,hProjector',by rwa [hRange],by rwa [hRange'],?_⟩
  intro o p R r hR hr hMargin F hF hM B B' hB hB' hBS hB'S hMatch
  have hMargin' : R + 2 * depth + unitCuspCut < r := by
    dsimp [depth]
    linarith [unitCuspCut_lt_half]
  have hRd : R ≤ r := by linarith
  have hSd : R+depth ≤ r := by linarith [unitCuspCut_pos]
  obtain ⟨hSB,hSub,hEq⟩ := hRead B hB
  obtain ⟨hSB',hSub',hEq'⟩ := hRead' B' hB'
  rw [← hRange] at hEq
  rw [← hRange'] at hEq'
  rw [hEq,hEq']
  have hCore :
      OrbitSurface.area Γ (B ∩ range T) = OrbitSurface.area Δ (B' ∩ range T') := by
    apply old_area_eq_of_matched_ball_sets Γ Δ F hM
      (B ∩ range T) (B' ∩ range T')
      (inter_subset_left.trans (hBS.trans (closedBall_subset_closedBall hRd)))
      (inter_subset_left.trans (hB'S.trans (closedBall_subset_closedBall hRd)))
      (hB'.inter hCT'.measurableSet)
    intro a
    refine ⟨fun h => ⟨(hMatch a).mp h.1,?_⟩,fun h => ⟨(hMatch a).mpr h.1,?_⟩⟩
    · apply (actual_unit_cusp_range_iff Δ g' P' T' hClass' hFrame' hRange' _).mpr
      apply (actual_unit_cusp_core_read_ambient Γ Δ hr F hF a ?_).mp
        ((actual_unit_cusp_range_iff Γ g P T hClass hFrame hRange _).mp h.2)
      linarith [unitCuspCut_lt_half, mem_closedBall.mp (hBS h.1)]
    · apply (actual_unit_cusp_range_iff Γ g P T hClass hFrame hRange _).mpr
      apply (actual_unit_cusp_core_read_ambient Γ Δ hr F hF a ?_).mpr
        ((actual_unit_cusp_range_iff Δ g' P' T' hClass' hFrame' hRange' _).mp h.2)
      linarith [unitCuspCut_lt_half, mem_closedBall.mp (hBS ((hMatch a).mpr h.1))]
  have hSwath : OrbitSurface.area Γ (unitSwathPreimageAt Γ depth P B) =
      OrbitSurface.area Δ (unitSwathPreimageAt Δ depth P' B') := by
    apply old_area_eq_of_matched_ball_sets Γ Δ F hM (unitSwathPreimageAt Γ depth P B) (unitSwathPreimageAt Δ depth P' B')
      ((hSub _ _ hBS).trans (closedBall_subset_closedBall hSd))
      ((hSub' _ _ hB'S).trans (closedBall_subset_closedBall hSd)) hSB'
    intro a
    refine ⟨actual_unit_cusp_swath_map_forward_at_depth Γ Δ hR hdepth.le hr hMargin' F hF g g' P P' T T'
      hClass hClass' hFrame hFrame' hVert hVert' hId hId' hRange hRange' B B' hBS
      (fun q => (hMatch q).mp) a,?_⟩
    intro ha
    have hF' : F.symm (ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le) =
        ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le :=
      F.symm_apply_eq.mpr hF.symm
    have hm := actual_unit_cusp_swath_map_forward_at_depth Δ Γ hR hdepth.le hr hMargin' F.symm hF' g' g P' P T' T
      hClass' hClass hFrame' hFrame hVert' hVert hId' hId hRange' hRange B' B hB'S
      (fun q hq => (hMatch (F.symm q)).mpr (by simpa only [F.apply_symm_apply] using hq)) (F a) ha
    simpa only [F.symm_apply_apply] using hm
  rw [hCore,hSwath]

/-- Two original surfaces with the same measured old ball give the
same projected masses for all corresponding Borel subsets of a
smaller ball. A buffer of `2 + unitCuspCut` suffices. -/
theorem actual_unit_projected_window_mass_matching :
    ∃ (P : ParabolicCuspClass Γ → SL(2,ℝ)) (P' : ParabolicCuspClass Δ → SL(2,ℝ))
      (T : OrbitSurface Γ → OrbitSurface Γ) (T' : OrbitSurface Δ → OrbitSurface Δ),
      Measurable T ∧ Measurable T' ∧ IsClosed (range T) ∧ IsClosed (range T') ∧
      IsUnitCuspProjector Γ T ∧ IsUnitCuspProjector Δ T' ∧
      Measure.map T (OrbitSurface.area Γ) = (OrbitSurface.area Γ).restrict (range T) +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      Measure.map T' (OrbitSurface.area Δ) = (OrbitSurface.area Δ).restrict (range T') +
        Measure.sum (fun c => physicalHorocycleArclength Δ (P' c) 1 1 (by norm_num)) ∧
      ∀ {o p : ℍ} {R r : ℝ} (_hR : 0 ≤ R) (hr : 0 < r), R+2+unitCuspCut < r →
        ∀ (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
            AmbientBall Δ (OrbitSurface.projection Δ p) r),
          F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
            ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le →
          ((OrbitSurface.area Γ).comap
            (Subtype.val : AmbientBall Γ (OrbitSurface.projection Γ o) r → OrbitSurface Γ)).map F =
            (OrbitSurface.area Δ).comap
              (Subtype.val : AmbientBall Δ (OrbitSurface.projection Δ p) r → OrbitSurface Δ) →
          ∀ (B : Set (OrbitSurface Γ)) (B' : Set (OrbitSurface Δ)),
            MeasurableSet B → MeasurableSet B' →
            B ⊆ closedBall (OrbitSurface.projection Γ o) R →
            B' ⊆ closedBall (OrbitSurface.projection Δ p) R →
            (∀ a : AmbientBall Γ (OrbitSurface.projection Γ o) r, a.val ∈ B ↔ (F a).val ∈ B') →
            Measure.map T (OrbitSurface.area Γ) B = Measure.map T' (OrbitSurface.area Δ) B' := by
  obtain ⟨P, P', T, T', hT, hT', hClosed, hClosed', hProjector, hProjector', hArea, hArea', hMass⟩ :=
    actual_unit_projected_window_mass_matching_one_margin Γ Δ
  refine ⟨P, P', T, T', hT, hT', hClosed, hClosed', hProjector, hProjector', hArea, hArea', ?_⟩
  intro o p R r hR hr hMargin
  exact hMass hR hr (by linarith [unitCuspCut_pos])

end WP.V5.Spectral.ActualFilledNormal
