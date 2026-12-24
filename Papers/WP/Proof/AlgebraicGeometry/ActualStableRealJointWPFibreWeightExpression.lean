import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreWeightedDisk

/-! Identification of each partition weight on the open orbit with its disk expression. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function _root_.Topology MeasureTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Liouville
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Surface

open Metric
local notation "G₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)
    [Smooth C.prestable.projection] (S : Forget.Fibre.System (Drop.forget hr) C)
    {G : SurfaceGroup} (K : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface G)
local notation "Γ₀" => linearGroup G
local notation "μ₀" => OrbitSurface.area (linearGroup G)

theorem globalWeight_eq (i : Fin S.size) :
    globalWeight hr C S K i = (projectedSet (measuredDisk hr C S K i)).indicator
      (fun p => S.cover.weight i i (projectedChart (measuredDisk hr C S K i) p)) := by
  funext p
  let D := S.disk i
  let x := K.symm (oldPoint Γ₀ p)
  by_cases h : D.inner x.point
  · have hm : p ∈ projectedSet (measuredDisk hr C S K i) := ⟨mem_univ _, h⟩
    rw [indicator_of_mem hm]
    let z := coordinate hr D x
    have hz : z ∈ ball (0 : ℂ) D.r := (coordinate_spec hr D (x := x) h).1
    have he : D.point z = x.point := (coordinate_spec hr D (x := x) h).2
    change D.cutoff x.point / S.total x.point = S.weight i i z
    rw [← he]
    by_cases hs : z ∈ ball (0 : ℂ) D.small.r
    · exact (S.weight_at i i hs).symm
    have hc : D.cutoff (D.point z) = 0 := by
      rw [D.cutoff_point hz]
      by_contra hn
      exact hs (D.half_small (ball_subset_closedBall
        (D.bump.support_eq ▸ (show z ∈ Function.support D.bump from hn))))
    rw [show S.weight i i z = 0 from Classical.byContradiction fun hn =>
      hs (S.weight_inner i (subset_tsupport _ hn)),hc,zero_div]
  · have hm : p ∉ projectedSet (measuredDisk hr C S K i) := fun hp => h hp.2
    rw [indicator_of_notMem hm]
    change D.cutoff x.point / S.total x.point = 0
    rw [Disk.cutoff,dite_eq_right h,zero_div]

theorem globalWeight_integrable (hf : μ₀ univ ≠ ⊤) (i : Fin S.size) :
    Integrable (globalWeight hr C S K i) μ₀ := by
  have : IsFiniteMeasure (μ₀) := ⟨lt_top_iff_ne_top.mpr hf⟩
  apply (integrable_const (1 : ℝ)).mono'
  · rw [globalWeight_eq]
    let e := measuredDisk hr C S K i
    have hc := (S.weight_smooth i i).continuous.comp_continuousOn (projected_continuous e)
    rw [aestronglyMeasurable_indicator_iff (projected_open e).measurableSet]
    exact (hc.aemeasurable (projected_open e).measurableSet).aestronglyMeasurable
  · exact Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (globalWeight_nonneg hr C S K i p)]
      exact globalWeight_le hr C S K i p

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
