import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibrePotentialLocalization

/-! Chart data at the two disjoint sets of zeroes and poles. A single
frame calculation is used for both zeroes and poles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter InnerProductSpace
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {ι : Type} [Fintype ι] {C : Cover ι}
    {g n k l u v : ℕ} {F : StableMarkedCurveFamily ground g n}
    {x : Triple F} {p q : Data x k l} {D : Cut F 3 u} {E : Cut F 2 v}
    {V : Type} [AddCommGroup V] [Module ℝ V] {T : Tests C V}
    {Ω : ι → ℂ → ℝ} {s s' t : V}

structure Formula (T : Tests C V) (Ω : ι → ℂ → ℝ) (p q : Data x k l)
    (D : Cut F 3 u) (E : Cut F 2 v) (s s' t : V) where
  zeroes : Disks p q D (ι × ℂ)
  poles : Disks p q E (ι × ℂ)
  positive : Centers C zeroes
  negative : Centers C poles
  frame : ι → ℂ → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (frame i)
  curvature : ∀ i z, z ∈ tsupport (C.weight i i) → Ω i z = dd (frame i) z
  log : ∀ i z, z ∈ tsupport (C.weight i i) →
    HarmonicAt ((T.value t i - frame i) - (positive.potential i - negative.potential i)) z
  zero_values : zeroes.Reads (T.eval (s - s'))
  pole_values : poles.Reads (T.eval (s - s'))

def Formula.localize (U : Formula T Ω p q D E s s' t) (hΩ : ∀ i, Continuous (Ω i))
    (hn : ∀ i z, 0 ≤ C.weight i i z) :
    (T.energy hΩ).Localization p q D E s s' t :=
  from_potentials U.positive U.negative T hΩ hn U.smooth s s' t U.curvature U.log
    U.zero_values U.pole_values

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
