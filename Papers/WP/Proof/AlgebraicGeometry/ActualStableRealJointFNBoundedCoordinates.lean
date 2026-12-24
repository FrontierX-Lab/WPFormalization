import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNBoundary

/-! A bounded coordinate image provides an integrable majorant for the regularized curvatures. -/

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


namespace Gauge

variable {hr} (G : Gauge hr) (L : Fin n → ℝ)

/-- Auxiliary coordinates may contract cusp ends. Their image needs only to be bounded. -/
def BoundedCoordinates (i : Idx) (p : V) : Prop :=
  ∃ U : Set V, IsOpen U ∧ p ∈ U ∧ ∃ f : V → V,
    let S := U ∩ smoothOpen hr i
    InjOn f S ∧ Bornology.IsBounded (f '' S) ∧ DifferentiableOn ℝ f S ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∃ A : V →L[ℝ] V,
        |A.det| * |(fderiv ℝ f x).det| = 1 ∧
        ‖((smoothSlice hr L).val.val i x).compContinuousLinearMap A‖ ≤ B ∧
        ‖(extDeriv (G.form i) x).compContinuousLinearMap A‖ ≤ B ∧
        ‖(fderiv ℝ (G.height i) x).comp A‖ *
          ‖(G.form i x).compContinuousLinearMap A‖ ≤ B

def LocalEnvelope (i : Idx) (p : V) : Prop :=
  ∃ b : V → ℝ, Integrable b ∧ (∀ x, 0 ≤ b x) ∧ ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i →
    ∀ j : ℕ, ‖liouville ((regular hr L (G.truncate j)).val.val i x)‖ ≤ b x

theorem bounded_det {U : Set V} (hU : IsOpen U) {f : V → V} (hf : InjOn f U)
    (hb : Bornology.IsBounded (f '' U)) (hd : DifferentiableOn ℝ f U) :
    IntegrableOn (fun x => |(fderiv ℝ f x).det|) U := by
  have he (x) (hx : x ∈ U) : HasFDerivWithinAt f (fderiv ℝ f x) U x :=
    (hd.differentiableAt (hU.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    hU.measurableSet he hf (fun _ => (1 : ℝ))).mp
      (integrableOn_const (hb.measure_lt_top.ne))
  simpa only [smul_eq_mul,mul_one] using h

theorem envelope (i : Idx) {p : V} (h : G.BoundedCoordinates L i p) :
    G.LocalEnvelope L i p := by
  obtain ⟨U,ho,hp,f,hf,hb,hd,B,hB,h⟩ := h
  let S := U ∩ smoothOpen hr i
  have hS : IsOpen S := ho.inter (smooth_open hr i)
  obtain ⟨C,hC,hc⟩ := transition_bound
  obtain ⟨M,hM,hm⟩ := liouville_bound d₀
    (show 0 ≤ B + (2 * (C * B) + B) by positivity)
  refine ⟨S.indicator (fun x => M * |(fderiv ℝ f x).det|), ?_, ?_, ?_⟩
  · exact (integrable_indicator_iff hS.measurableSet).mpr
      ((bounded_det hS hf hb hd).const_mul M)
  · exact fun _ => indicator_nonneg (fun _ _ => by positivity) _
  filter_upwards [ho.mem_nhds hp] with x hx hs j
  have he : x ∈ S := ⟨hx,hs⟩
  rw [indicator_of_mem he]
  obtain ⟨A,hA,h₁,h₂,h₃⟩ := h x he
  have hn : 0 < |A.det| := lt_of_le_of_ne (abs_nonneg _) (by
    intro hh
    rw [← hh,zero_mul] at hA
    exact zero_ne_one hA)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_left_comm _ M,hA,mul_one]
  have hl := hm _ (G.regular_bound hC hc L j i hs A h₁ h₂ h₃)
  rwa [liouville_pullback,norm_mul,Real.norm_eq_abs] at hl

end Gauge
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
