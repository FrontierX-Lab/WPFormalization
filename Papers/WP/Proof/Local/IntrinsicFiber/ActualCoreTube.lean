import Papers.WP.Proof.Local.IntrinsicFiber.ActualCutLift
import Papers.WP.Proof.Local.IntrinsicFiber.LabeledFunnelArea

/-! Sum the actual one-sided funnel bands without losing any labeled
physical boundary or the original, possibly cuspidal, core. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Local.IntrinsicFiber

open WP.V5.Local WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Representation.SurfaceGroup) (l : SL2Lift (Representation.Deck Γ))
  {k : ℕ} (β : BoundarySystem Γ k) (C : Set ℍ) (hCore : C = CoreCover.coreDomain Γ.val.group)
  (o : ℍ) (ho : o ∈ interior C)
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "K" => l.group

include hCore o ho in
/-- The exact closed metric neighborhood of the same complete native core
has its true area plus the area of precisely its original labeled funnels. -/
theorem actual_labeled_core_neighborhood_area (hInv : Invariant K C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (r : ℝ) (hr : 0 ≤ r) :
    OrbitSurface.area K {p | infDist p (imageDomain K C) ≤ r} =
      OrbitSurface.area K (imageDomain K C) +
        ENNReal.ofReal ((∑ i : Fin k, β.lengths i) * Real.sinh r) := by
  let Y := imageDomain K C
  let U : Set (OrbitSurface K) := {p | infDist p Y ≤ r}
  let V (i : Fin k) := labeledExterior Γ l β C hCore o ho i
  have hV : (⋃ i, V i) = Yᶜ := labeledExterior_cover Γ l β C hCore o ho hInv hc hconv hgeo
  have hVopen (i : Fin k) : IsOpen (V i) := labeledExterior_isOpen Γ l β C hCore o ho i
  have hU : MeasurableSet U := (isClosed_le (continuous_infDist_pt Y) continuous_const).measurableSet
  have hY : Y ⊆ U := by
    intro p hp
    change infDist p Y ≤ r
    rwa [Metric.infDist_zero_of_mem hp]
  have he : U = Y ∪ ⋃ i, V i ∩ U := by
    ext p
    constructor
    · intro hp
      by_cases h : p ∈ Y
      · exact Or.inl h
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hV.symm ▸ (show p ∈ Yᶜ from h))
        exact Or.inr (mem_iUnion.mpr ⟨i, hi, hp⟩)
    · rintro (hp | hp)
      · exact hY hp
      · obtain ⟨i, _, hi⟩ := mem_iUnion.mp hp
        exact hi
  have hVY (i : Fin k) : V i ⊆ Yᶜ := fun p hp => hV ▸ mem_iUnion.mpr ⟨i, hp⟩
  have hDisj : Disjoint Y (⋃ i, V i ∩ U) := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i, hi, _⟩ := mem_iUnion.mp hq
    exact hVY i hi hp
  have hPair : Pairwise fun i j => Disjoint (V i ∩ U) (V j ∩ U) :=
    fun i j hij => (labeledExterior_pairwise_disjoint Γ l β C hCore o ho hInv hc hconv hgeo
      hij).mono inter_subset_left inter_subset_left
  have hM (i : Fin k) : MeasurableSet (V i ∩ U) := (hVopen i).measurableSet.inter hU
  have hArea (i : Fin k) :
      OrbitSurface.area K (V i ∩ U) = ENNReal.ofReal (β.lengths i * Real.sinh r) :=
    labeled_exterior_band_area Γ l β C hCore o ho hInv hc hconv hgeo i r
  change OrbitSurface.area K U =
    OrbitSurface.area K Y + ENNReal.ofReal ((∑ i : Fin k, β.lengths i) * Real.sinh r)
  rw [he, measure_union hDisj (MeasurableSet.iUnion hM), measure_iUnion hPair hM, tsum_fintype]
  simp_rw [hArea]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (β.lengths_pos i).le (Real.sinh_nonneg_iff.mpr hr)), ← Finset.sum_mul]

end WP.V5.Local.IntrinsicFiber
