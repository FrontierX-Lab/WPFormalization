import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNTiling

/-! Counting differentiable lifts with the full finite stabilizer in the physical measure. -/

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

variable {d m : ℕ} {Q : Type} [MeasurableSpace Q] {p : RealModel d → Q}
  {D : Set (RealModel d)} {π : Fin m → RealModel d → Q} {v : Fin m → RealModel d → ℝ}
local notation "E" => RealModel d

def push (π : Fin m → E → Q) (v : Fin m → E → ℝ) : Measure Q :=
  ∑ i, (volume.withDensity (fun z => ENNReal.ofReal (v i z))).map (π i)

/-- A local sheet-count identity of Jacobians determines the full restricted quotient measure. -/
theorem trace_measure {H : Type} [Finite H] [Nonempty H]
    (T : ∀ i, H → Tiling D p (π i) (v i))
    (hp : Measurable p) (hπ : ∀ i, Measurable (π i)) (hv : ∀ i, Measurable (v i))
    (hD : MeasurableSet D) (hI : MeasurableSet (p '' D))
    (h : ∀ᵐ x : E, x ∈ D → (∑ i, ∑' a : H, (T i a).density x) = 1) :
    (push π v).restrict (p '' D) =
      (Nat.card H : ℝ≥0∞)⁻¹ • (volume.restrict D).map p := by
  let _ := Fintype.ofFinite H
  have e : (fun x => ∑ i, ∑ a : H, (T i a).density x) =ᵐ[volume]
      D.indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [h] with x hx
    by_cases h' : x ∈ D
    · rw [indicator_of_mem h']
      simpa only [tsum_fintype] using hx h'
    · rw [indicator_of_notMem h']
      simp only [fun i a => (T i a).outside h', Finset.sum_const_zero]
  ext A hA
  have hi := lintegral_congr_ae (ae_restrict_of_ae (s := p ⁻¹' A) e)
  rw [setLIntegral_indicator hD, setLIntegral_one, inter_comm D,
    ← Measure.restrict_apply (hp hA), ← Measure.map_apply hp hA,
    lintegral_finsetSum' _ (fun i _ => Finset.aemeasurable_fun_sum _
      fun a _ => ((T i a).measurable (hv i)).restrict)] at hi
  have hi' (i : Fin m) :
      (∫⁻ x in p ⁻¹' A, ∑ a : H, (T i a).density x) =
      (Nat.card H : ℝ≥0∞) * ((volume.withDensity
        (fun z => ENNReal.ofReal (v i z))).map (π i)) (A ∩ p '' D) := by
    rw [lintegral_finsetSum' _ (fun a _ => ((T i a).measurable (hv i)).restrict)]
    simp only [fun a => (T i a).unfold_measure hp (hπ i) (hv i) hI hA,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  simp_rw [hi'] at hi
  rw [← Finset.mul_sum] at hi
  have hn : (Nat.card H : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [Measure.restrict_apply hA, push, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul, ← hi, ← mul_assoc, ENNReal.inv_mul_cancel hn (by simp), one_mul]

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
