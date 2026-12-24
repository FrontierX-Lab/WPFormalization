import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FiniteSideUniqueness

/-! The unscreened physical root fibre of a fixed-area cap on the
original finite surface, with at most one side for each waist. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The original open root fibre of any side of this waist of the given area. -/
def nativeCapInteriorAtArea (c : Classes.Primitive Δ) (A : ℝ≥0∞) : Set (OrbitSurface Δ) :=
  ⋃ x : {q : OrbitSurface Δ // q ∉ Classes.trace Δ c ∧
    OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ q) = A},
    connectedComponentIn (Classes.trace Δ c)ᶜ x.val

theorem isOpen_nativeCapInteriorAtArea (c : Classes.Primitive Δ) (A : ℝ≥0∞) :
    IsOpen (nativeCapInteriorAtArea Δ c A) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Δ) :=
    (OrbitSurface.isOpenQuotientMap_projection Δ).isQuotientMap.locallyPathConnectedSpace
  have hK : IsCompact (Classes.trace Δ c) := by
    rw [FiniteCut.trace_eq_projection_fundamentalSegment]
    exact (FiniteCut.fundamentalSegment_compact Δ c).image (OrbitSurface.continuous_projection Δ)
  exact isOpen_iUnion fun _ => hK.isClosed.isOpen_compl.connectedComponentIn

private theorem native_equal_area_cap_side_unique (c : Classes.Primitive Δ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) (A : ℝ≥0∞)
    (hArea : A + A < OrbitSurface.area Δ univ)
    (x y : OrbitSurface Δ) (hx : x ∉ Classes.trace Δ c) (hy : y ∉ Classes.trace Δ c)
    (hxA : OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ x) = A)
    (hyA : OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ y) = A) :
    connectedComponentIn (Classes.trace Δ c)ᶜ x =
      connectedComponentIn (Classes.trace Δ c)ᶜ y := by
  by_contra hne
  have hUnion := (actual_separating_waist_sides Δ c hSimple x y hx hy hne).1
  have hZero : OrbitSurface.area Δ (Classes.trace Δ c) = 0 := by
    have h := actual_primitive_root_fibre_area_le Δ c 0
    simp only [Real.sinh_zero,mul_zero,ENNReal.ofReal_zero] at h
    exact nonpos_iff_eq_zero.mp ((measure_mono (fun _ hp => (infDist_zero_of_mem hp).le)).trans h)
  have hb : OrbitSurface.area Δ (Classes.trace Δ c)ᶜ ≤ A + A := by
    rw [← hUnion]
    exact (measure_union_le _ _).trans_eq (by rw [hxA,hyA])
  have hAll := measure_union_le (μ:=OrbitSurface.area Δ) (Classes.trace Δ c) (Classes.trace Δ c)ᶜ
  rw [union_compl_self,hZero,zero_add] at hAll
  exact (hAll.trans hb).not_gt hArea

/-- Two roots on caps of this area on the same physical waist lie on
the same actual side once the ambient area is larger than two caps. -/
theorem native_small_cap_sides_eq (c : Classes.Primitive Δ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) (A : ℝ≥0∞)
    (hArea : A + A < OrbitSurface.area Δ univ)
    (x y : OrbitSurface Δ) (hx : x ∉ Classes.trace Δ c) (hy : y ∉ Classes.trace Δ c)
    (hxA : OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ x) = A)
    (hyA : OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ y) = A) :
    connectedComponentIn (Classes.trace Δ c)ᶜ x =
      connectedComponentIn (Classes.trace Δ c)ᶜ y :=
  native_equal_area_cap_side_unique Δ c hSimple A hArea x y hx hy hxA hyA

/-- In the fixed-type positive-genus prelimit one waist contributes at most
one area-sized side, even before imposing a marked screen or cusp depth. -/
theorem nativeCapInteriorAtArea_measure_le (c : Classes.Primitive Δ)
    (hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c))) (A : ℝ≥0∞)
    (hArea : A + A < OrbitSurface.area Δ univ) :
    OrbitSurface.area Δ (nativeCapInteriorAtArea Δ c A) ≤ A := by
  let V := {q : OrbitSurface Δ // q ∉ Classes.trace Δ c ∧
    OrbitSurface.area Δ (connectedComponentIn (Classes.trace Δ c)ᶜ q) = A}
  by_cases hV : Nonempty V
  · obtain ⟨x⟩ := hV
    have hEq : nativeCapInteriorAtArea Δ c A =
        connectedComponentIn (Classes.trace Δ c)ᶜ x.val := by
      apply Subset.antisymm
      · apply iUnion_subset
        intro y
        exact (native_equal_area_cap_side_unique Δ c hSimple A hArea y.val x.val
          y.property.1 x.property.1 y.property.2 x.property.2).subset
      · exact subset_iUnion (fun y : V => connectedComponentIn (Classes.trace Δ c)ᶜ y.val) x
    rw [hEq,x.property.2]
  · let : IsEmpty V := not_nonempty_iff.mp hV
    change (OrbitSurface.area Δ) (⋃ y : V, connectedComponentIn (Classes.trace Δ c)ᶜ y.val) ≤ A
    simp

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
