import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutArea

/-! Integration against the sum of the actual chart measures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

theorem integrate_projected_density {d m : ℕ} {Q : Type} [MeasurableSpace Q]
    {ν : Measure Q} {π : Fin m → RealModel d → Q} {v : Fin m → RealModel d → ℝ}
    {f : Q → ℝ} (hf : Integrable f ν)
    (hπ : ∀ i, Measurable (π i)) (hv : ∀ i, Measurable (v i))
    (hn : ∀ i, 0 ≤ᵐ[volume] v i) (hm : ν = push π v)
    (q : Fin m → RealModel d → ℝ)
    (he : ∀ i, ∀ᵐ z : RealModel d, v i z * f (π i z) = q i z) :
    (∀ i, Integrable (q i)) ∧ (∫ x, f x ∂ν) = ∑ i, ∫ z, q i z := by
  let c (i : Fin m) (z : RealModel d) := ENNReal.ofReal (v i z)
  let μ (i : Fin m) := (volume.withDensity (c i)).map (π i)
  change ν = ∑ i, μ i at hm
  rw [hm] at hf ⊢
  have hu (i : Fin m) (hi : i ∈ Finset.univ) : Integrable f (μ i) :=
    integrable_finsetSum_measure.mp hf i hi
  have ht (i : Fin m) : Integrable (q i) ∧ (∫ x, f x ∂μ i) = ∫ z, q i z := by
    have hd : Measurable (c i) := (hv i).ennreal_ofReal
    have hb : ∀ᵐ z, c i z < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have ha := hu i (Finset.mem_univ i)
    have hs := ha.aestronglyMeasurable
    have ha' := (integrable_map_measure hs (hπ i).aemeasurable).mp ha
    have hq : (fun z => (c i z).toReal • f (π i z)) =ᵐ[volume] q i := by
      filter_upwards [hn i,he i] with z hz heq
      rw [smul_eq_mul,show (c i z).toReal = v i z from ENNReal.toReal_ofReal hz,heq]
    refine ⟨((integrable_withDensity_iff_integrable_smul' hd hb).mp ha').congr hq,?_⟩
    unfold μ
    rw [integral_map (hπ i).aemeasurable hs,integral_withDensity_eq_integral_toReal_smul hd hb]
    exact integral_congr_ae hq
  refine ⟨fun i => (ht i).1,?_⟩
  rw [integral_finsetSum_measure hu]
  exact Finset.sum_congr rfl fun i _ => (ht i).2

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
