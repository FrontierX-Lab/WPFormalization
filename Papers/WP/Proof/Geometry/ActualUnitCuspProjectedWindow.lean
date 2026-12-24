import Papers.WP.Proof.Geometry.ActualUnitCuspProjectedTransport
import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! The exact projected compact observations retain the marked root even
when it belongs to an open cusp. All distances come from the old surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.MeasuredGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

variable (Γ Δ : Subgroup SL(2,ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- This is the old ambient ball in the root-augmented retained core,
with the original area pushed by the actual cusp projection. -/
def projectedUnitWindow (T : OrbitSurface Γ → OrbitSurface Γ)
    (o : OrbitSurface Γ) (R : ℝ≥0) : PointedMeasured where
  Carrier := ↥(closedBall o (R : ℝ) ∩ (range T ∪ {o}))
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := ⟨o,mem_closedBall_self R.property,Or.inr rfl⟩
  measure := (OrbitSurface.area Γ).map T |>.comap Subtype.val

/-- The old measured-ball isometry identifies the two actual projected
windows with their original absolute projected areas, including the
root as a point even when it is outside the retained core. -/
theorem actual_unit_projected_window_isometry_one_margin :
    ∃ (P : ParabolicCuspClass Γ → SL(2,ℝ)) (P' : ParabolicCuspClass Δ → SL(2,ℝ))
      (T : OrbitSurface Γ → OrbitSurface Γ) (T' : OrbitSurface Δ → OrbitSurface Δ),
      Measurable T ∧ Measurable T' ∧
      IsClosed (range T) ∧ IsClosed (range T') ∧
      IsUnitCuspProjector Γ T ∧ IsUnitCuspProjector Δ T' ∧
      Measure.map T (OrbitSurface.area Γ) = (OrbitSurface.area Γ).restrict (range T) +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      Measure.map T' (OrbitSurface.area Δ) = (OrbitSurface.area Δ).restrict (range T') +
        Measure.sum (fun c => physicalHorocycleArclength Δ (P' c) 1 1 (by norm_num)) ∧
      ∀ {o p : ℍ} (R : ℝ≥0) {r : ℝ} (hr : 0 < r), (R : ℝ)+1 ≤ r →
        ∀ (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
            AmbientBall Δ (OrbitSurface.projection Δ p) r),
          F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
            ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le →
          ((OrbitSurface.area Γ).comap
            (Subtype.val : AmbientBall Γ (OrbitSurface.projection Γ o) r → OrbitSurface Γ)).map F =
            (OrbitSurface.area Δ).comap
              (Subtype.val : AmbientBall Δ (OrbitSurface.projection Δ p) r → OrbitSurface Δ) →
          RootedMeasuredIsometry (projectedUnitWindow Γ T (OrbitSurface.projection Γ o) R)
            (projectedUnitWindow Δ T' (OrbitSurface.projection Δ p) R) := by
  obtain ⟨P,P',T,T',hT,hT',hClosed,hClosed',hProjector,hProjector',hArea,hArea',hMass⟩ :=
    actual_unit_projected_window_mass_matching_one_margin Γ Δ
  refine ⟨P,P',T,T',hT,hT',hClosed,hClosed',hProjector,hProjector',hArea,hArea',?_⟩
  intro o p R r hr hMargin F hF hM
  let a := OrbitSurface.projection Γ o
  let b := OrbitSurface.projection Δ p
  let X := projectedUnitWindow Γ T a R
  let Y := projectedUnitWindow Δ T' b R
  let K := closedBall a (R : ℝ) ∩ (range T ∪ {a})
  let K' := closedBall b (R : ℝ) ∩ (range T' ∪ {b})
  have hRad : (R : ℝ) ≤ r := by linarith
  let i (x : X) : AmbientBall Γ a r := ⟨x.val,closedBall_subset_closedBall hRad x.property.1⟩
  let j (y : Y) : AmbientBall Δ b r := ⟨y.val,closedBall_subset_closedBall hRad y.property.1⟩
  have hDist (x : AmbientBall Γ a r) : dist (F x).val b = dist x.val a := by
    change dist (F x) (ambientBallRoot Δ b r hr.le) = dist x (ambientBallRoot Γ a r hr.le)
    rw [←hF,F.dist_eq]
  have hRoot (x : AmbientBall Γ a r) : x.val = a ↔ (F x).val = b := by
    exact ⟨fun h => dist_eq_zero.mp (by rw [hDist,h,dist_self]),
      fun h => dist_eq_zero.mp (by rw [←hDist,h,dist_self])⟩
  have hCar (x : AmbientBall Γ a r) : x.val ∈ K ↔ (F x).val ∈ K' := by
    have hSmall : x.val ∈ closedBall a (R : ℝ) ↔ (F x).val ∈ closedBall b (R : ℝ) := by
      rw [mem_closedBall,mem_closedBall,hDist]
    have hC (hx : x.val ∈ closedBall a (R : ℝ)) : x.val ∈ range T ↔ (F x).val ∈ range T' := by
      rw [hProjector.1,hProjector'.1]
      apply actual_unit_cusp_core_read_ambient Γ Δ hr F hF x
      linarith [unitCuspCut_lt_half, mem_closedBall.mp hx]
    refine ⟨fun hx => ⟨hSmall.mp hx.1,?_⟩,fun hx => ⟨hSmall.mpr hx.1,?_⟩⟩
    · rcases hx.2 with h | h
      · exact Or.inl ((hC hx.1).mp h)
      · exact Or.inr ((hRoot x).mp h)
    · rcases hx.2 with h | h
      · exact Or.inl ((hC (hSmall.mpr hx.1)).mpr h)
      · exact Or.inr ((hRoot x).mpr h)
  have hInv (y : Y) : (F.symm (j y)).val ∈ K := by
    apply (hCar (F.symm (j y))).mpr
    rw [F.apply_symm_apply]
    exact y.property
  let e : X ≃ᵢ Y := {
    toFun := fun x => ⟨(F (i x)).val,(hCar (i x)).mp x.property⟩
    invFun := fun y => ⟨(F.symm (j y)).val,hInv y⟩
    left_inv := fun x => by
      apply Subtype.ext
      change (F.symm (j ⟨(F (i x)).val,(hCar (i x)).mp x.property⟩)).val = x.val
      have he : j ⟨(F (i x)).val,(hCar (i x)).mp x.property⟩ = F (i x) := Subtype.ext rfl
      rw [he,F.symm_apply_apply]
    right_inv := fun y => by
      apply Subtype.ext
      change (F (i ⟨(F.symm (j y)).val,hInv y⟩)).val = y.val
      have he : i ⟨(F.symm (j y)).val,hInv y⟩ = F.symm (j y) := Subtype.ext rfl
      rw [he,F.apply_symm_apply]
    isometry_toFun := Isometry.of_dist_eq (fun x y => F.dist_eq (i x) (i y))
  }
  refine ⟨e,?_,?_⟩
  · apply Subtype.ext
    change (F (ambientBallRoot Γ a r hr.le)).val = b
    exact congrArg Subtype.val hF
  · have hK : IsClosed K := isClosed_closedBall.inter (hClosed.union isClosed_singleton)
    have hK' : IsClosed K' := isClosed_closedBall.inter (hClosed'.union isClosed_singleton)
    apply Measure.ext
    intro S hS
    have he : Measurable (e : X → Y) := e.continuous.measurable
    rw [Measure.map_apply he hS]
    let A : Set K' := S
    let B : Set K := e ⁻¹' A
    have hA : MeasurableSet A := hS
    have hB : MeasurableSet B := hA.preimage he
    let μ := (OrbitSurface.area Γ).map T
    let ν := (OrbitSurface.area Δ).map T'
    change (μ.comap (Subtype.val : K → OrbitSurface Γ)) B =
      (ν.comap (Subtype.val : K' → OrbitSurface Δ)) A
    have hLeft : (μ.comap (Subtype.val : K → OrbitSurface Γ)) B = μ (Subtype.val '' B) := by
      rw [comap_subtype_coe_apply hK.measurableSet]
    have hRight : (ν.comap (Subtype.val : K' → OrbitSurface Δ)) A = ν (Subtype.val '' A) := by
      rw [comap_subtype_coe_apply hK'.measurableSet]
    rw [hLeft,hRight]
    refine hMass R.property hr hMargin F hF hM _ _
      ((MeasurableEmbedding.subtype_coe hK.measurableSet).measurableSet_image.mpr hB)
      ((MeasurableEmbedding.subtype_coe hK'.measurableSet).measurableSet_image.mpr hA)
      (fun _ h => by obtain ⟨z,_,rfl⟩ := h; exact z.property.1)
      (fun _ h => by obtain ⟨z,_,rfl⟩ := h; exact z.property.1) ?_
    intro x
    constructor
    · rintro ⟨z,hz,hx⟩
      have hι : i z = x := Subtype.ext hx
      exact ⟨e z,(show e z ∈ A from hz),congrArg (fun q => (F q).val) hι⟩
    · rintro ⟨z,hz,hx⟩
      have hι : j z = F x := Subtype.ext hx
      have hν : i (e.symm z) = F.symm (j z) := Subtype.ext rfl
      have hν' : i (e.symm z) = x := by rw [hν,hι,F.symm_apply_apply]
      have hz' : e.symm z ∈ B := by
        show e (e.symm z) ∈ (A : Set Y)
        exact (e.apply_symm_apply z).symm ▸ (show z ∈ (A : Set Y) from hz)
      exact ⟨e.symm z,hz',congrArg Subtype.val hν'⟩

/-- The old measured-ball isometry identifies the two actual projected
windows with their original absolute projected areas, including the
root as a point even when it is outside the retained core. -/
theorem actual_unit_projected_window_isometry :
    ∃ (P : ParabolicCuspClass Γ → SL(2,ℝ)) (P' : ParabolicCuspClass Δ → SL(2,ℝ))
      (T : OrbitSurface Γ → OrbitSurface Γ) (T' : OrbitSurface Δ → OrbitSurface Δ),
      Measurable T ∧ Measurable T' ∧
      IsClosed (range T) ∧ IsClosed (range T') ∧
      IsUnitCuspProjector Γ T ∧ IsUnitCuspProjector Δ T' ∧
      Measure.map T (OrbitSurface.area Γ) = (OrbitSurface.area Γ).restrict (range T) +
        Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) ∧
      Measure.map T' (OrbitSurface.area Δ) = (OrbitSurface.area Δ).restrict (range T') +
        Measure.sum (fun c => physicalHorocycleArclength Δ (P' c) 1 1 (by norm_num)) ∧
      ∀ {o p : ℍ} (R : ℝ≥0) {r : ℝ} (hr : 0 < r), (R : ℝ)+2+unitCuspCut < r →
        ∀ (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
            AmbientBall Δ (OrbitSurface.projection Δ p) r),
          F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
            ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le →
          ((OrbitSurface.area Γ).comap
            (Subtype.val : AmbientBall Γ (OrbitSurface.projection Γ o) r → OrbitSurface Γ)).map F =
            (OrbitSurface.area Δ).comap
              (Subtype.val : AmbientBall Δ (OrbitSurface.projection Δ p) r → OrbitSurface Δ) →
          RootedMeasuredIsometry (projectedUnitWindow Γ T (OrbitSurface.projection Γ o) R)
            (projectedUnitWindow Δ T' (OrbitSurface.projection Δ p) R) := by
  obtain ⟨P, P', T, T', hT, hT', hClosed, hClosed', hProjector, hProjector', hArea, hArea', hMatch⟩ :=
    actual_unit_projected_window_isometry_one_margin Γ Δ
  refine ⟨P, P', T, T', hT, hT', hClosed, hClosed', hProjector, hProjector', hArea, hArea', ?_⟩
  intro o p R r hr hMargin
  exact hMatch R hr (by linarith [unitCuspCut_pos])

end WP.V5.Spectral.ActualFilledNormal
