import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginNearestLeafDistance

/-! The full-area sample and its rounded nearest leaf use the same original
red contour clock. The exceptional abscissas have actual area zero. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped MatrixGroups UpperHalfPlane ENNReal unitInterval

namespace WP.V5.Brownian.BC

open Common FirstCut CyclicReroot WP.V5.Brownian.BC.Geometry WP.V5.Brownian FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet

private theorem finiteOriginLiftAbscissa_ae_ne (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (x : ℝ) :
    let P := finiteOriginUnitFrame t (F.realize t)
    ∀ᵐ z ∂fullAreaUpstairsKernel (finiteCofiniteGroup F t), (P⁻¹ • finiteOriginLift F (t,z)).re ≠ x := by
  intro P
  let Γ := finiteCofiniteGroup F t
  let S := originSectionRegion (F.realize t).cusps.lift.group P
  let lift (z : ℍ) := finiteOriginLift F (t,z)
  have hLift : Measurable lift := (measurable_finiteOriginLift F).comp (measurable_const.prodMk measurable_id)
  let L : Set ℍ := {z | z.re = x}
  let g (z : ℍ) := P⁻¹ • z
  let V := g ⁻¹' L
  have hL : MeasurableSet L := UpperHalfPlane.continuous_re.measurable (measurableSet_singleton x)
  have hG : MeasurePreserving g volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) volume
  have hV : MeasurableSet V := hL.preimage hG.measurable
  have hNull : volume V = 0 := (hG.measure_preimage hL.nullMeasurableSet).trans (volume_vertical_line x)
  rw [ae_iff]
  simp only [not_ne_iff]
  change (fullAreaUpstairsKernel Γ) (lift ⁻¹' V) = 0
  rw [←Measure.map_apply hLift hV,fullAreaUpstairsKernel_map_finiteOriginLift F t,
    Measure.smul_apply,Measure.restrict_apply hV]
  rw [show volume (V ∩ S) = 0 from measure_mono_null inter_subset_left hNull,smul_zero]

private theorem open_clock_window_time (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (i : Fin (finiteContourOppositeVisits t.val).length) (b : ℝ) :
    let D := ((finiteContourOppositeVisits t.val).length:ℝ)
    let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
    let s := developedContourTime (finiteOriginIndexedContourAbscissa f t) b
    b ∈ Ioo (x i.val) (x (i.val+1)) →
      (i.val:ℝ) ≤ D*(s:ℝ) ∧ D*(s:ℝ) ≤ ((i.val+1:ℕ):ℝ) := by
  intro D x s hb
  have hD : 0 < D := Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
  have hW : 0 < x (i.val+1)-x i.val :=
    sub_pos.mpr (strictMono_liftContourAbscissas _ (Nat.lt_succ_self i.val))
  let θ := (b-x i.val)/(x (i.val+1)-x i.val)
  have hθ₀ : 0 < θ := div_pos (sub_pos.mpr hb.1) hW
  have hθ₁ : θ < 1 := (div_lt_one hW).mpr (by linarith only [hb.2])
  let y := (i.val:ℝ)+θ
  have hy₀ : 0 ≤ y := add_nonneg (by positivity) hθ₀.le
  have hy₁ : y ≤ D := by
    have hIdx : ((i.val+1:ℕ):ℝ) ≤ D := Nat.cast_le.mpr i.isLt
    rw [Nat.cast_add,Nat.cast_one] at hIdx
    dsimp only [y]
    linarith only [hθ₁,hIdx]
  let r : I := ⟨y/D, div_nonneg hy₀ hD.le,(div_le_one hD).mpr hy₁⟩
  have hR : D*(r:ℝ) = y := by
    change D*(y/D) = y
    field_simp [hD.ne']
  have hFloor : ⌊y⌋₊ = i.val := by
    apply (Nat.floor_eq_iff hy₀).mpr
    dsimp only [y]
    constructor <;> linarith only [hθ₀,hθ₁]
  have hVal : finiteOriginIndexedContourAbscissa f t r = b := by
    rw [finiteOriginIndexedContourAbscissa,ite_eq_left hN,hR,interpolateContourAbscissas,hFloor]
    change x i.val+(x (i.val+1)-x i.val)*(y-(i.val:ℝ)) = b
    rw [show y-(i.val:ℝ) = θ by dsimp only [y]; ring]
    dsimp only [θ]
    field_simp [hW.ne']
    ring
  have hs : s = r := by
    change developedContourTime (finiteOriginIndexedContourAbscissa f t) b = r
    rw [←hVal,developedContourTime_inverse (finiteOriginIndexedContourAbscissa_strictMono f t)]
  rw [hs,hR,Nat.cast_add,Nat.cast_one]
  dsimp only [y]
  constructor <;> linarith only [hθ₀,hθ₁]

/-- The actual area-point coupling obeys the nearest-leaf bound on the
original quotient. Every hypotheses about the clock can be supplied
by the original jointly Borel open-visit construction. -/
theorem finiteOrigin_actual_fullArea_nearest_leaf_distance_of_open_windows
    (F : ClassicalFiniteGeometrySource) (f : StrictFiniteTree 0 → ContourCornerTag → ℝ)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (hZero : f t none = 0)
    (ε : ℝ) (hε : 0 < ε)
    (hAngles : ∀ (v : Vertex (.inl t.val)) (ab : ℝ × ℝ), vertexAngles (.inl t.val) v = some ab →
      ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2)) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    let D := (finiteContourOppositeVisits t.val).length
    let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
    letI : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection R.cusps.lift.group
    let times := actualOppositeContourLeafTimes t.val.1.numLeaves t
    let H := maxExtremeBranchLength (decode t.val.1 t.val.2)
    x D = 1 →
    (∀ i : Fin D, let q := finiteOppositeVisitAt t.val i
      ∃ (v w : Vertex (.inl t.val)) (δ : R.cusps.lift.group),
        v.val = tagParent q.1 ∧ w.val = some q.1 ∧
        AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0 ∧
        finiteOriginOpenVisitOccupied t R v w 1 δ (x i.val) (x (i.val+1))) →
    ∀ᵐ z ∂fullAreaUpstairsKernel (finiteCofiniteGroup F t),
      let y := P⁻¹ • finiteOriginLift F (t,z)
      let s := developedContourTime (finiteOriginIndexedContourAbscissa f t) y.re
      let a := finitePhysicalLeafAddressAt t (nearestLeafIndex times s)
      dist (π z) (π (finiteLeafHorocycleRepresentative t a)) ≤
        finiteOriginUnitCuspDepth F t z + 2*finiteOriginVerticalDepth F t z +
          (2*(H:ℝ)+6)*(2*Real.log (Real.pi/ε))+1 := by
  intro R P D x π times H hPeriod hVisit
  let : DiscreteTopology R.cusps.lift.group := R.cusps.discrete
  let : IsCancelSMul R.cusps.lift.group ℍ := R.cusps.free
  have hInit : x 0 = 0 := by
    change finiteOriginIndexedVisitPhase f t 0 = 0
    rw [finiteOriginIndexedVisitPhase_initial,hZero]
  have hAvoid : ∀ᵐ z ∂fullAreaUpstairsKernel (finiteCofiniteGroup F t),
      ∀ k : ℕ, (P⁻¹ • finiteOriginLift F (t,z)).re ≠ x k :=
    ae_all_iff.mpr (fun k => finiteOriginLiftAbscissa_ae_ne F t (x k))
  filter_upwards [finiteOrigin_unit_cusp_depth_at_vertical_red_foot F t,hAvoid] with z hz hzAvoid
  let y := P⁻¹ • finiteOriginLift F (t,z)
  let s := developedContourTime (finiteOriginIndexedContourAbscissa f t) y.re
  let a := finitePhysicalLeafAddressAt t (nearestLeafIndex times s)
  obtain ⟨b,hRe,hIm,hVertical,hDepth⟩ := hz
  have hYrange : y.re ∈ Ico (0:ℝ) 1 := (finiteOriginLift_mem_originSection F (t,z)).1
  have hFind : ∃ k : ℕ, y.re < x k := ⟨D,hPeriod.symm ▸ hYrange.2⟩
  let k := Nat.find hFind
  have hk : y.re < x k := Nat.find_spec hFind
  have hkD : k ≤ D := Nat.find_min' hFind (hPeriod.symm ▸ hYrange.2)
  have hkPos : 0 < k := by
    by_contra! h0
    have he : k = 0 := Nat.eq_zero_of_le_zero h0
    rw [he,hInit] at hk
    exact (not_lt_of_ge hYrange.1) hk
  let i : Fin D := ⟨k-1,by omega⟩
  have hiNext : i.val+1 = k := by dsimp only [i]; omega
  have hiLower : x i.val < y.re := lt_of_le_of_ne
    (le_of_not_gt (Nat.find_min hFind (by dsimp only [i,k]; omega))) (Ne.symm (hzAvoid i.val))
  have hiUpper : y.re < x (i.val+1) := hiNext.symm ▸ hk
  have hClock := open_clock_window_time f t hN i y.re ⟨hiLower,hiUpper⟩
  obtain ⟨v,w,δ,hV,hW,hSide,hOccupied⟩ := hVisit i
  have hb : b.re ∈ Ioo (x i.val) (x (i.val+1)) := by rw [hRe]; exact ⟨hiLower,hiUpper⟩
  have hbIm : b.im = originRedHeight R.cusps.lift.group P b.re := by rwa [hRe]
  have hNear := finiteOrigin_red_foot_dist_nearest_original_leaf F t hN ε hε hAngles s i hClock
    (x i.val) (x (i.val+1)) v w δ hV hW hSide hOccupied b hb hbIm
  have hLift : π (finiteOriginLift F (t,z)) = π z :=
    (WP.V5.Task2.CriticalMoving.Joint.liftForward_bijective (finiteCofiniteGroup F t).val
      R.cusps.lift).injective (projection_finiteOriginLift F (t,z))
  have hProj : dist (π z) (π (P • b)) ≤ finiteOriginVerticalDepth F t z := by
    change finiteOriginVerticalDepth F t z = dist y b at hVertical
    rw [←hLift,hVertical]
    refine (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le R.cusps.lift.group _ _).trans_eq ?_
    have hY : P • y = finiteOriginLift F (t,z) := smul_inv_smul P _
    exact (congrArg (fun q => dist q (P • b)) hY.symm).trans ((isometry_smul ℍ P).dist_eq y b)
  have hTriangle := dist_triangle (π z) (π (P • b)) (π (finiteLeafHorocycleRepresentative t a))
  change dist (π z) (π (finiteLeafHorocycleRepresentative t a)) ≤ _
  linarith only [hNear,hTriangle,hProj,hDepth]

end WP.V5.Brownian.BC
