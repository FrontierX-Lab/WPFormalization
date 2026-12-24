import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibrePatchSum

/-! A partition of the original chart volume from countably many weighted inverses.
Only the almost everywhere partition of unity is needed, so ramification may be omitted. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

variable {d e M N : ℕ}

structure Subdivision (e M N : ℕ) where
  region : Fin M → Set (RealModel e)
  measurable_region : ∀ i, MeasurableSet (region i)
  patch : Fin M → Fin N → ℕ → Patch e
  partition : ∀ i, ∀ᵐ x, (∑ j, ∑' k, ((patch i j k).share x : ℝ≥0∞)) =
    (region i).indicator (1 : RealModel e → ℝ≥0∞) x

namespace Subdivision

variable (D : Subdivision e M N) (h : e = d + 1)

theorem region_volume (i : Fin M) :
    volume.restrict (D.region i) =
      ∑ j, Measure.sum (fun k => volume.withDensity (fun x => ↑((D.patch i j k).share x))) := by
  let r (j : Fin N) (k : ℕ) (x : RealModel e) : ℝ≥0∞ := ↑((D.patch i j k).share x)
  have hm (j : Fin N) (k : ℕ) : Measurable (r j k) :=
    (D.patch i j k).measurable_share.coe_nnreal_ennreal
  have he : (D.region i).indicator (1 : RealModel e → ℝ≥0∞) =ᵐ[volume]
      ∑' j, ∑' k, r j k := by
    filter_upwards [D.partition i] with x hx
    simp only [ENNReal.tsum_apply, tsum_fintype]
    exact hx.symm
  have h' (j : Fin N) : Measurable (∑' k, r j k) := by
    have hj : (∑' k, r j k) = fun x => ∑' k, r j k x := by
      funext x
      exact ENNReal.tsum_apply
    rw [hj]
    exact Measurable.tsum (hm j)
  rw [← withDensity_indicator_one (D.measurable_region i), withDensity_congr_ae he,
    withDensity_tsum h', Measure.sum_fintype]
  exact Finset.sum_congr rfl fun j _ => withDensity_tsum (hm j)

def slices : Slices (volume : Measure (RealModel e)) (volume : Measure (RealModel d))
    parameterMeasure M N where
  region := D.region
  lift i j := applyPatch h (fun k => (D.patch i j k).fn)
  jac i j := applyPatch h (fun k => (D.patch i j k).weight)
  measurable i j := applyPatch_measurable h fun k => (D.patch i j k).measurable_fn
  density i j := applyPatch_measurable h fun k => (D.patch i j k).weight_measurable
  volume_eq i := (D.region_volume i).trans
    (Finset.sum_congr rfl fun j _ => (column_volume h (D.patch i j)).symm)

theorem in_domain (i : Fin M) (j : Fin N) (z : Column d)
    (hj : (D.slices h).jac i j z ≠ 0) :
    coordinates h (z.1,z.2.2) ∈ (D.patch i j z.2.1).dom := by
  by_contra hn
  apply hj
  change (D.patch i j z.2.1).weight (coordinates h (z.1,z.2.2)) = 0
  rw [Patch.weight, Patch.jac, Set.indicator_of_notMem hn, zero_mul]

end Subdivision

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
