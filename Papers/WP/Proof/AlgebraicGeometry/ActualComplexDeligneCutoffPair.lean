import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCutoffGreen

/-! Comparison with any continuous residual by a compact correction on each plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {ι : Type} [Fintype ι] {C : Cover ι}
    {g n k l a b : ℕ} {F : StableMarkedCurveFamily ground g n}
    {x : Triple F} {p q : Data x k l} {D : Cut F 3 a} {E : Cut F 2 b}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {L : Disks p q D (ι × ℂ)} {K : Disks p q E (ι × ℂ)}
    (B : Centers C L) (H : Centers C K)
    (T : Tests C V) {Ω : ι → ℂ → ℝ} (hΩ : ∀ i, Continuous (Ω i))
    (hn : ∀ i z, 0 ≤ C.weight i i z)

include hn in
theorem corrected_test (s t : V) (r c : ι → ℂ → ℝ)
    (hr : ∀ i, Continuous (r i))
    (hc : ∀ i, Test (c i))
    (hd : ∀ i z, z ∈ tsupport (C.weight i i) →
      r i z - T.residual Ω t i z = dd (c i) z)
    (he : ∀ i z, c i z ≠ 0 → C.weight i i =ᶠ[𝓝 z] 1 ∧ HarmonicAt (T.value s i) z) :
    (T.energy hΩ).test t s = C.integral (fun i z => T.value s i z * r i z) := by
  rw [T.test hΩ hn]
  apply Finset.sum_congr rfl
  intro i _
  symm
  apply sub_eq_zero.mp
  have hf := (T.smooth s i).continuous
  erw [← integral_sub (Tests.weight_int (C := C) i (hf.mul (hr i)))
    (Tests.weight_int (C := C) i (hf.mul (T.continuous_residual hΩ t i)))]
  have hw : Test (C.weight i i) := ⟨C.smooth i i,C.compact i⟩
  refine Eq.trans ?_ (correction_zero hw (T.smooth s i) (hc i) (he i))
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport (C.weight i i)
  · rw [← hd i z hz]
    simp only [Pi.mul_apply]
    ring
  have hz' : C.weight i i z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
  simp only [Pi.mul_apply,hz',zero_mul,sub_zero]

include hn in
theorem corrected_parts (s t : V) (c : ι → ℂ → ℝ)
    (hc : ∀ i, Test (c i))
    (hd : ∀ i z, z ∈ tsupport (C.weight i i) →
      (B.density i z - H.density i z) - T.residual Ω t i z = dd (c i) z)
    (he : ∀ i z, c i z ≠ 0 → C.weight i i =ᶠ[𝓝 z] 1 ∧ HarmonicAt (T.value s i) z) :
    (T.energy hΩ).test t s =
      L.test ((T.energy hΩ).value s) - K.test ((T.energy hΩ).value s) := by
  have hf (i) := (T.smooth s i).continuous
  rw [corrected_test T hΩ hn s t (fun i => B.density i - H.density i) c
    (fun i => (B.continuous i).sub (H.continuous i)) hc hd he]
  change _ = L.test (fun w => T.value s w.1 w.2) - K.test (fun w => T.value s w.1 w.2)
  rw [← B.sum _ hf, ← H.sum _ hf, Cover.integral, Cover.integral, Cover.integral,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  erw [← integral_sub (Tests.weight_int (C := C) i ((hf i).mul (B.continuous i)))
    (Tests.weight_int (C := C) i ((hf i).mul (H.continuous i)))]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply,mul_sub,Pi.mul_apply]

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
