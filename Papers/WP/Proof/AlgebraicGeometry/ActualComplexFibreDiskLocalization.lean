import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDiskIntegral

/-! The localization used in the change of a determinant symbol follows from
the pointwise smooth divisor equation on the support of the partition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
open _root_.AlgebraicGeometry CategoryTheory

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {ι : Type} [Fintype ι] {C : Cover ι}
    {g n k l a b : ℕ} {F : StableMarkedCurveFamily ground g n}
    {x : Triple F} {p q : Data x k l} {D : Cut F 3 a} {E : Cut F 2 b}

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {L : Disks p q D (ι × ℂ)} {K : Disks p q E (ι × ℂ)}
    (B : Centers C L) (H : Centers C K)
    (T : Tests C V) {Ω : ι → ℂ → ℝ} (hΩ : ∀ i, Continuous (Ω i))
    (hn : ∀ i z, 0 ≤ C.weight i i z)

include hn in
theorem parts (s t : V) (hd : ∀ i z, z ∈ tsupport (C.weight i i) →
    T.residual Ω t i z = B.density i z - H.density i z) :
    (T.energy hΩ).test t s =
      L.test ((T.energy hΩ).value s) - K.test ((T.energy hΩ).value s) := by
  have hf (i) := (T.smooth s i).continuous
  rw [T.test hΩ hn]
  change _ = L.test (fun w => T.value s w.1 w.2) - K.test (fun w => T.value s w.1 w.2)
  rw [← B.sum _ hf, ← H.sum _ hf, Cover.integral, Cover.integral, Cover.integral,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  erw [← integral_sub (Tests.weight_int (C := C) i ((hf i).mul (B.continuous i)))
    (Tests.weight_int (C := C) i ((hf i).mul (H.continuous i)))]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport (C.weight i i)
  · simp only [hd i z hz, mul_sub, Pi.mul_apply]
  · have he : C.weight i i z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    simp only [he, zero_mul, sub_zero]

def localize (hn : ∀ i z, 0 ≤ C.weight i i z) (s s' t : V)
    (hd : ∀ i z, z ∈ tsupport (C.weight i i) →
    T.residual Ω t i z = B.density i z - H.density i z)
    (hl : L.Reads (T.eval (s - s'))) (hk : K.Reads (T.eval (s - s'))) :
    (T.energy hΩ).Localization p q D E s s' t where
  zeroes := L
  poles := K
  chartZero := hl
  chartPole := hk
  parts := parts B H T hΩ hn (s - s') t hd

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
