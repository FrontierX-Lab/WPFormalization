import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFiniteHeightEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffInput

/-! Compact integrability and linear growth of a complementary test. -/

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

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

namespace Boundary

variable {hr} {K : Set (RealModel (WP.dimension g n))}

theorem integrate_chart (i : Index (families hr)) (hk : IsCompact K)
    (hi : K ⊆ (charts hr).C.chart i)
    {f : V → ℝ} (h : ∀ p ∈ K, ∃ U : Set V, IsOpen U ∧ p ∈ U ∧
      IntegrableOn f (U ∩ smoothOpen hr i)) :
    IntegrableOn f K := by
  refine LocallyIntegrableOn.integrableOn_isCompact ?_ hk
  intro p hp
  obtain ⟨U, ho, hu, hf⟩ := h p hp
  refine ⟨U ∩ K, inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu)) self_mem_nhdsWithin, ?_⟩
  have h' : IntegrableOn f ((U ∩ K) ∩ smoothOpen hr i) :=
    hf.mono_set (fun _ hx => ⟨hx.1.1, hx.2⟩)
  refine h'.congr_set_ae ?_
  filter_upwards [Drop.ae_curve hr i] with x hx
  apply propext
  exact ⟨fun hm => ⟨hm, hi hm.2, hx (hi hm.2)⟩, fun hm => hm.1⟩

theorem test_bound {d k : ℕ} (e : k + 2 = 2 * d) {D : ℝ} (hd : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (τ : Alt d k) (α : Alt d 2), ‖τ‖ ≤ D →
      ‖TestDensity.value e τ α‖ ≤ L * ‖α‖ := by
  let A := ContinuousAlternatingMap.apply ℝ (RealModel d) ℝ (Pi.basisFun ℝ (Fin (2 * d)))
  let W := actualRealContinuousWedge (E := RealModel d) k 2
  refine ⟨‖A‖ * (‖W‖ * D), by positivity, ?_⟩
  intro τ α hτ
  rw [mul_assoc]
  refine (A.le_opNorm (TestDensity.top e (W τ α))).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [TestDensity.top_norm]
  exact ((W τ).le_opNorm α).trans (mul_le_mul_of_nonneg_right ((W.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hτ (norm_nonneg _))) (norm_nonneg _))

end Boundary

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
