import Papers.WP.Proof.Coefficients.ClassifiedWeight.EndpointSimple
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.FixedGenusClassical
import Papers.WP.Proof.Statements.V5.CoefficientsWindows.VolumeComponents
import Papers.WP.Proof.Coefficients.V5FixedGenusTails.LiteralPowers
import Papers.WP.Proof.Coefficients.V5SphereCapConvolutions.Literal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! Cusp endpoint estimates in Appendix U on the common geometric WP family. -/

namespace WP

open Filter Set WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open scoped _root_.Topology BigOperators
open AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointGeometry jointTheory)
open V5.Stage1.ActualBoundaryGraph V5.Stage1.BoundaryGraph

section Classified

open V5.Stage1.ClassifiedWeight V5.Stage1.ClassifiedCoefficient

theorem joint_classified_weight_cusp_endpoint_bound
    (h₀ k σ u₀ v₀ w c : ℕ) (p : Fin w → ℕ) (h a kC : Fin c → ℕ)
    (hc : c = 1 ∨ c = 2) (hp : ∀ i, 1 ≤ p i)
    (hgenus : (∑ i, h i) = h₀) (hCarrierSlots : (∑ i, kC i) = k)
    (hCarrier : ∀ i, Stable (h i) (a i + kC i)) (hSlots : (∑ i, p i) + u₀ + 2 * v₀ + 2 * σ = k)
    (hConnected : u₀ + v₀ + w + c ≤ k - σ + 1) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let R : ℝ := 2 * (h₀ : ℝ) + k - u₀ + w - c - 1
    let B : ℝ := (5 * (h₀ : ℝ) + 3 * ((k : ℝ) - u₀ - c) - σ - v₀) / 2
    ∃ C : ℝ, 0 < C ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop → ∀ᶠ j in atTop,
      ∀ (Lc : ∀ i, Fin (capDegrees u₀ v₀ i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ)
        (L : ∀ i, Fin (kC i) → ℝ),
        (∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) →
        (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) →
        let F := classifiedLabeledWeight jointTheory jointGeometry
          h₀ k σ u₀ v₀ w c p h a kC (gs j) (ns j) Lc Ls L
        0 ≤ F ∧ F / (ns j : ℝ) ^ c ≤ C * (gs j : ℝ) ^ (-R) *
          (1 - primitiveSaddleX (gs j) (ns j) / xCritical) ^ B := by
  exact actual_classified_weight_cusp_endpoint_bound jointTheory jointGeometry
    h₀ k σ u₀ v₀ w c p h a kC hc hp hgenus hCarrierSlots hCarrier hSlots hConnected L₀ hL₀

theorem joint_simple_classified_weight_cusp_endpoint_bound
    (q u₀ v₀ w : ℕ) (hq : q = 1 ∨ q = 2) (p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hSlots : (∑ i, p i) + u₀ + 2 * v₀ = 2 * q) (hConnected : u₀ + v₀ + w ≤ q + 1)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let R : ℝ := (q : ℝ) - 1 - u₀ + w
    let B : ℝ := (3 * (q : ℝ) - 3 * u₀ - v₀) / 2
    ∃ C : ℝ, 0 < C ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop → ∀ᶠ j in atTop,
      ∀ (Lc : ∀ i, Fin (capDegrees u₀ v₀ i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) →
        let F := actualSimpleClassifiedLabeledWeight jointTheory jointGeometry
          q u₀ v₀ w p (gs j) (ns j) Lc Ls
        0 ≤ F ∧ F / (ns j : ℝ) ^ q ≤ C * (gs j : ℝ) ^ (-R) *
          (1 - primitiveSaddleX (gs j) (ns j) / xCritical) ^ B := by
  exact actual_simple_classified_weight_cusp_endpoint_bound jointTheory jointGeometry
    q u₀ v₀ w hq p hp hSlots hConnected L₀ hL₀

end Classified

/-- Stability gives a positive exponent. Use the original Taylor coefficient and the
literal power of the index in (U.4), including the stable genus-zero cases. -/
theorem joint_fixed_genus_marked_coefficients (g p : ℕ) (hs : Stable g p) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun j : ℕ =>
      realCoeff (iteratedDeriv p (Phi jointTheory g)) j * xCritical ^ j /
        Real.rpow (j : ℝ) ((5 * (g : ℝ) - 5) / 2 + p - 1)) atTop (𝓝 C) := by
  have hα : 0 < (5 * (g : ℝ) - 5) / 2 + p := by
    have h : 5 < 5 * g + 2 * p := by unfold Stable at hs; omega
    have hr : (5 : ℝ) < 5 * g + 2 * p := by exact_mod_cast h
    linarith
  obtain ⟨C, hC, hlim⟩ :=
    fixed_genus_stable_marked_coefficients jointTheory jointGeometry g p hs hα
  let β := (5 * (g : ℝ) - 5) / 2 + p - 1
  have ht := hlim.mul (V5.Stage1.FixedGenusTails.successor_index_power_ratio β)
  rw [mul_one] at ht
  refine ⟨C, hC, ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hjs : 0 < (j : ℝ) + 1 := by positivity
  have hne : ((j : ℝ) + 1) ^ β ≠ 0 := (Real.rpow_pos_of_pos hjs β).ne'
  change (fixedGenusMarkedCoefficient jointTheory jointGeometry g p j * xCritical ^ j /
    Real.rpow ((j : ℝ) + 1) β) * Real.rpow (((j : ℝ) + 1) / (j : ℝ)) β =
    realCoeff (iteratedDeriv p (Phi jointTheory g)) j * xCritical ^ j / Real.rpow (j : ℝ) β
  rw [V5.Stage1.FixedGenusMarked.marked_coefficient_eq_taylor jointTheory jointGeometry g p j hs]
  simp only [Real.rpow_eq_pow]
  rw [Real.div_rpow hjs.le hjp.le]
  field_simp

theorem joint_fixed_genus_marked_boundary_factor (g p : ℕ) (hs : Stable g p)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      ∀ L : Fin p → ℝ, (∀ i, L i ∈ Icc 0 L₀) →
        |wpVolume jointGeometry g (p + j) (extendBoundaryLengths (p + j) L) /
          cuspVolume jointGeometry g (p + j) -
          ∏ i, boundaryFactor y₀ (L i)| ≤ ε := by
  exact fixed_genus_marked_boundary_factor jointTheory jointGeometry g p hs L₀ hL₀

section Sphere

open V5.SphereCap V5.Local.SphereFamily V5.CoefficientsVolume.PlanarCap

theorem joint_sphere_cap_product_source_uniform (b : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    TendstoUniformlyOn
     (fun n : ℕ => fun L : Fin b → Fin 1 → ℝ =>
      PowerSeries.coeff n (∏ i, boundarySeries jointTheory jointGeometry 0 1 (L i)) /
        realCoeff (iteratedDeriv 1 (Phi jointTheory 0)) n)
     (fun L => ∑ i : Fin b, boundaryFactor y₀ (L i 0) *
       (∏ j ∈ Finset.univ.erase i,
          (planarCapSeries jointTheory jointGeometry (L j 0) xCritical).re))
     atTop {L | ∀ i j, L i j ∈ Icc (0 : ℝ) L0} := by
  exact actual_sphere_cap_product_source_uniform jointTheory jointGeometry b L0 hL0

theorem joint_sphere_mixed_cap_source_uniform (b : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    TendstoUniformlyOn
     (fun n : ℕ => fun x : (Fin 2 → ℝ) × (Fin b → Fin 1 → ℝ) =>
      PowerSeries.coeff n (boundarySeries jointTheory jointGeometry 0 2 x.1 *
        capProductSeries jointTheory jointGeometry b (fun _ => 1) x.2) /
       realCoeff (iteratedDeriv 2 (Phi jointTheory 0)) n)
     (fun x => (∏ i, boundaryFactor y₀ (x.1 i)) *
       (∏ j, (planarCapSeries jointTheory jointGeometry (x.2 j 0) xCritical).re))
     atTop {x | (∀ i, x.1 i ∈ Icc (0 : ℝ) L0) ∧ (∀ i j, x.2 i j ∈ Icc (0 : ℝ) L0)} := by
  exact actual_sphere_mixed_cap_source_uniform jointTheory jointGeometry b L0 hL0

theorem joint_sphere_cap_product_asymptotic (b : ℕ) (hb : 0 < b) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (L : Fin b → Fin 1 → ℝ) (hL : ∀ i j, L i j ∈ Icc (0 : ℝ) L0) :
    Tendsto (fun n : ℕ =>
      PowerSeries.coeff n (∏ i, boundarySeries jointTheory jointGeometry 0 1 (L i)) /
     (realCoeff (iteratedDeriv 1 (Phi jointTheory 0)) n *
      (∑ i : Fin b, boundaryFactor y₀ (L i 0) *
       (∏ j ∈ Finset.univ.erase i,
          (planarCapSeries jointTheory jointGeometry (L j 0) xCritical).re))))
      atTop (𝓝 1) := by
  exact actual_sphere_cap_product_asymptotic jointTheory jointGeometry b hb L0 hL0 L hL

theorem joint_sphere_mixed_cap_asymptotic (b : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (x : (Fin 2 → ℝ) × (Fin b → Fin 1 → ℝ))
    (hL : (∀ i, x.1 i ∈ Icc (0 : ℝ) L0) ∧ (∀ i j, x.2 i j ∈ Icc (0 : ℝ) L0)) :
    Tendsto (fun n : ℕ =>
      PowerSeries.coeff n (boundarySeries jointTheory jointGeometry 0 2 x.1 *
        capProductSeries jointTheory jointGeometry b (fun _ => 1) x.2) /
       (realCoeff (iteratedDeriv 2 (Phi jointTheory 0)) n *
        ((∏ i, boundaryFactor y₀ (x.1 i)) *
          (∏ j, (planarCapSeries jointTheory jointGeometry (x.2 j 0) xCritical).re))))
      atTop (𝓝 1) := by
  exact actual_sphere_mixed_cap_asymptotic jointTheory jointGeometry b L0 hL0 x hL

end Sphere

end WP
