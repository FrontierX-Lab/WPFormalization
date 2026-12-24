import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDiskLocalization
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRegularizedPotential

/-! The local logarithmic formula implies the full Green localization for
moving determinant symbols on a fibre covered by finitely many disks. -/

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


variable {m : ι → ℂ → ℝ} (hm : ∀ i, ContDiff ℝ ∞ (m i))

include hm in
theorem residual (t : V)
    (hl : ∀ i z, z ∈ tsupport (C.weight i i) → Ω i z = dd (m i) z)
    (hh : ∀ i z, z ∈ tsupport (C.weight i i) →
      HarmonicAt ((T.value t i - m i) - (B.potential i - H.potential i)) z)
    (i : ι) (z : ℂ) (hz : z ∈ tsupport (C.weight i i)) :
    T.residual Ω t i z = B.density i z - H.density i z := by
  have h₁ : ContDiff ℝ ∞ (T.value t i - m i) := (T.smooth t i).sub (hm i)
  have h₂ : ContDiff ℝ ∞ (B.potential i - H.potential i) :=
    (B.smooth i).sub (H.smooth i)
  have he := harmonic (f := (T.value t i - m i) - (B.potential i - H.potential i))
    (h₁.sub h₂) (hh i z hz)
  rw [sub h₁ h₂, sub (T.smooth t i) (hm i), sub (B.smooth i) (H.smooth i),
    B.curvature, H.curvature] at he
  change Ω i z - dd (T.value t i) z = _
  rw [hl i z hz]
  linarith

def from_potentials (hn : ∀ i z, 0 ≤ C.weight i i z)
    (hm : ∀ i, ContDiff ℝ ∞ (m i)) (s s' t : V)
    (hl : ∀ i z, z ∈ tsupport (C.weight i i) → Ω i z = dd (m i) z)
    (hh : ∀ i z, z ∈ tsupport (C.weight i i) →
      HarmonicAt ((T.value t i - m i) - (B.potential i - H.potential i)) z)
    (hL : L.Reads (T.eval (s - s'))) (hK : K.Reads (T.eval (s - s'))) :
    (T.energy hΩ).Localization p q D E s s' t :=
  localize B H T hΩ hn s s' t (residual B H T hm t hl hh) hL hK

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
