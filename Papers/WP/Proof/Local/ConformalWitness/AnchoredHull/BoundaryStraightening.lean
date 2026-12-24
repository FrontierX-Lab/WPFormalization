import Papers.WP.Proof.Geometry.HyperbolicPrimitiveLoopMinimum
import Papers.WP.Proof.Geometry.ActualExteriorArc.PhysicalLength
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The actual perimeter comparison for a boundary loop and its freely
homotopic primitive geodesic, with normalized Hausdorff one-measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

private theorem edist_le_h1_of_preconnected {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {T : Set X} (hT : IsPreconnected T)
    {x y : X} (hx : x ∈ T) (hy : y ∈ T) :
    edist y x ≤ (Measure.hausdorffMeasure 1 : Measure X) T := by
  let g := fun z : X => dist z x
  have hLip : LipschitzWith 1 g := LipschitzWith.dist_left x
  have hI : Icc 0 (dist y x) ⊆ g '' T :=
    (hT.image g hLip.continuous.continuousOn).ordConnected.out
      ⟨x, hx, dist_self x⟩ ⟨y, hy, rfl⟩
  calc
    edist y x = volume (Icc 0 (dist y x)) := by rw [edist_dist, Real.volume_Icc, sub_zero]
    _ = (Measure.hausdorffMeasure 1 : Measure ℝ) (Icc 0 (dist y x)) := by rw [hausdorffMeasure_real]
    _ ≤ (Measure.hausdorffMeasure 1 : Measure ℝ) (g '' T) := measure_mono hI
    _ ≤ (Measure.hausdorffMeasure 1 : Measure X) T := by
      simpa only [ENNReal.coe_one, ENNReal.rpow_one, one_mul] using
        hLip.hausdorffMeasure_image_le (d := 1) zero_le_one T

/-- The actual metric length of a simple traversed boundary is at most
the physical perimeter of its image. The repeated endpoint of a loop
does not create a second copy of its boundary length. -/
theorem simple_closedLoop_length_le_trace_h1 {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (f : ClosedLoop X)
    (hInject : InjOn f.map (Ico (0 : unitInterval) 1)) :
    f.length ≤ (Measure.hausdorffMeasure 1 : Measure X) (range f.map) := by
  let H := (Measure.hausdorffMeasure 1 : Measure X)
  have hUniv : (univ : Set unitInterval) = Icc 0 1 := by
    ext t
    exact ⟨fun _ => t.property, fun _ => mem_univ _⟩
  change eVariationOn f.map univ ≤ H (range f.map)
  rw [hUniv, ← eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt (f.map.continuous.continuousWithinAt)]
  apply iSup_le
  rintro ⟨n, u, hu, huMem⟩
  let J (i : Fin n) := f.map '' Ico (u i) (u ((i : ℕ) + 1))
  have hIntervals (i : Fin n) : Icc (u i) (u ((i : ℕ) + 1)) ⊆ Ico (0 : unitInterval) 1 := by
    intro t ht
    exact ⟨(huMem i).1.trans ht.1, ht.2.trans_lt (huMem _).2⟩
  have hClosed (i : Fin n) : IsClosed (f.map '' Icc (u i) (u ((i : ℕ) + 1))) :=
    (isCompact_Icc.image f.map.continuous).isClosed
  have hMeas (i : Fin n) : MeasurableSet (J i) := by
    have he : J i = (f.map '' Icc (u i) (u ((i : ℕ) + 1))) \ {f.map (u ((i : ℕ) + 1))} := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, ?_⟩
        intro hEq
        exact ht.2.ne (hInject (hIntervals i ⟨ht.1, ht.2.le⟩) (huMem _) hEq)
      · rintro ⟨⟨t, ht, rfl⟩, hh⟩
        have hne : t ≠ u ((i : ℕ) + 1) := fun he => hh (congrArg f.map he)
        exact ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩, rfl⟩
    rw [he]
    exact (hClosed i).measurableSet.diff (measurableSet_singleton _)
  have hDis : Pairwise fun i j => Disjoint (J i) (J j) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have hEq : a = b := hInject (hIntervals i ⟨ha.1, ha.2.le⟩) (hIntervals j ⟨hb.1, hb.2.le⟩) he.symm
    rcases lt_or_gt_of_ne hne with hij | hji
    · have h : u ((i : ℕ) + 1) ≤ u j := hu (Nat.succ_le_of_lt hij)
      exact (lt_irrefl a) (ha.2.trans_le (h.trans (hEq.symm ▸ hb.1)))
    · have h : u ((j : ℕ) + 1) ≤ u i := hu (Nat.succ_le_of_lt hji)
      exact (lt_irrefl b) (hb.2.trans_le (h.trans (hEq ▸ ha.1)))
  have hPart (i : Fin n) : edist (f.map (u ((i : ℕ) + 1))) (f.map (u i)) ≤ H (J i) := by
    let a := u i
    let b := u ((i : ℕ) + 1)
    have hab : a ≤ b := hu (Nat.le_succ _)
    have hp : IsPreconnected (f.map '' Icc a b) :=
      isPreconnected_Icc.image _ f.map.continuous.continuousOn
    have hBound := edist_le_h1_of_preconnected hp
      (mem_image_of_mem f.map (left_mem_Icc.mpr hab))
      (mem_image_of_mem f.map (right_mem_Icc.mpr hab))
    have hCover : f.map '' Icc a b ⊆ J i ∪ {f.map b} := by
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.eq_or_lt with h | h
      · exact Or.inr (congrArg f.map h)
      · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
    let : NullSingletonClass H := Measure.nullSingletonClass_hausdorff X zero_lt_one
    have hZero : H {f.map b} = 0 := measure_singleton _
    refine hBound.trans ((measure_mono hCover).trans ?_)
    have h := measure_union_le (μ := H) (J i) {f.map b}
    rwa [hZero, add_zero] at h
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ i : Fin n, H (J i) := Finset.sum_le_sum (fun i _ => hPart i)
    _ = H (⋃ i, J i) := by rw [measure_iUnion hDis hMeas, tsum_fintype]
    _ ≤ H (range f.map) := measure_mono (iUnion_subset fun _ => image_subset_range _ _)

/-- An actual primitive waist freely homotopic to an original simple
boundary loop has length at most the original boundary's physical H¹. -/
theorem primitive_waist_length_le_original_frontier
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (Ω : Set (OrbitSurface Γ)) (c : Classes.Primitive Γ) (f : ClosedLoop (OrbitSurface Γ))
    (hInject : InjOn f.map (Ico (0 : unitInterval) 1))
    (hTrace : range f.map ⊆ frontier Ω)
    (hHomotopy : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic f) :
    ENNReal.ofReal (Classes.length Γ c) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω) := by
  exact (primitiveLoop_length_minimal Γ (Classes.representative Γ c) f hHomotopy).trans
    ((simple_closedLoop_length_le_trace_h1 f hInject).trans (measure_mono hTrace))

/-- For an embedded primitive waist, the actual physical frontier measure
of its trace is exactly the period used by the free-loop comparison. -/
theorem simple_primitive_waist_h1_eq_length
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ)
    (hSimple : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c))) :
    (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (Classes.trace Γ c) =
      ENNReal.ofReal (Classes.length Γ c) := by
  let u := Classes.representative Γ c
  let L := Classes.length Γ c
  let f := primitiveLoop Γ u
  let g := OrbitSurface.projection Γ ∘ u.axis
  have hL : 0 < L := Classes.length_pos Γ c
  have hTrace : Classes.trace Γ c = g '' Icc 0 L := by
    rw [FiniteCut.trace_eq_projection_fundamentalSegment]
    change OrbitSurface.projection Γ '' (u.axis '' Icc 0 L) = g '' Icc 0 L
    rw [image_image]
    rfl
  have hRange : range f.map = Classes.trace Γ c := by
    rw [hTrace]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(t : ℝ) * L, ⟨mul_nonneg t.property.1 hL.le,
        by simpa only [one_mul] using mul_le_mul_of_nonneg_right t.property.2 hL.le⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      let s : unitInterval := ⟨t / L, div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
      refine ⟨s, ?_⟩
      change g ((t / L) * L) = g t
      rw [div_mul_cancel₀ _ hL.ne']
  have hInj : InjOn f.map (Ico (0 : unitInterval) 1) := by
    intro s hs t ht he
    have hS : (s : ℝ) * L ∈ Ico 0 L :=
      ⟨mul_nonneg s.property.1 hL.le, by
        simpa only [one_mul] using mul_lt_mul_of_pos_right (show (s : ℝ) < 1 from hs.2) hL⟩
    have hT : (t : ℝ) * L ∈ Ico 0 L :=
      ⟨mul_nonneg t.property.1 hL.le, by
        simpa only [one_mul] using mul_lt_mul_of_pos_right (show (t : ℝ) < 1 from ht.2) hL⟩
    apply Subtype.ext
    exact mul_right_cancel₀ hL.ne' (hSimple hS hT he)
  apply le_antisymm
  · rw [hTrace]
    have hLipschitz := WP.V5.Stage1.ExteriorArc.projected_geodesic_lipschitz Γ u.axis u.isometry
    have h := hLipschitz.hausdorffMeasure_image_le (d := 1) zero_le_one (Icc 0 L)
    simpa only [ENNReal.coe_one, ENNReal.rpow_one, one_mul, hausdorffMeasure_real,
      Real.volume_Icc, sub_zero] using h
  · have h := simple_closedLoop_length_le_trace_h1 f hInj
    rw [hRange, show f.length = ENNReal.ofReal L from primitiveLoop_length Γ u] at h
    exact h

end WP.V5.Local.ConformalWitness.AnchoredHull
