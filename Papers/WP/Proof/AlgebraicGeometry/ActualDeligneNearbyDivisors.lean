import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneZeroLifting

/-! A neighbourhood on the original parameter space suffices even
when no common labelling of the nearby zeroes has been chosen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol Openness Filter
open scoped _root_.Topology

variable {R K : Type} [CommRing R] [Field K] {g n d e r : ℕ} {S : Scheme.{0}}
    {G : StableMarkedCurveFamily S g n} {p : pt R ⟶ S}
    {T : Type} [TopologicalSpace T] {x : T} {z : T → (pt K ⟶ pt R)}

def ContinuousAtPoint (z : T → (pt K ⟶ pt R)) (x : T) : Prop :=
  ∀ a : R, (Spec.preimage (z x)).hom a ≠ 0 →
    ∀ᶠ y in 𝓝 x, (Spec.preimage (z y)).hom a ≠ 0

theorem nearby (hz : ContinuousAtPoint z x)
    {U : Set (pt R)} (hu : IsOpen U) (hx : z x (IsLocalRing.closedPoint K) ∈ U) :
    ∀ᶠ y in 𝓝 x, z y (IsLocalRing.closedPoint K) ∈ U := by
  obtain ⟨a,ha,he⟩ := principal hu (z x) hx
  exact (hz a ha).mono fun y hy => he (z y) hy

variable [IsAlgClosed K]
    {v : actualStablePowerPiece (cartesianStableFamily G p) d}
    {u : actualStablePowerPiece (cartesianStableFamily G p) e}
    {C : Divisor (cartesianStableFamily G (z x ≫ p)) d}
    {D : Divisor (cartesianStableFamily G (z x ≫ p)) e}

theorem near_divisor (hz : ContinuousAtPoint z x) (a : PowerFrame G d r)
    (h : records G p (z x) v C) :
    ∀ᶠ y in 𝓝 x, ∃ E : Divisor (cartesianStableFamily G (z y ≫ p)) d,
      records G p (z y) v E := by
  have ht := nearby hz (isOpen_good _) (lift_good G p (z x) v C h)
  exact ht.mono fun y hy => realize G p (z y) v a hy

theorem near_apart (hz : ContinuousAtPoint z x)
    (h : records G p (z x) v C) (k : records G p (z x) u D) (ha : Apart C.toCut D.toCut) :
    ∀ᶠ y in 𝓝 x, ∀ (E : Divisor (cartesianStableFamily G (z y ≫ p)) d)
      (L : Divisor (cartesianStableFamily G (z y ≫ p)) e),
      records G p (z y) v E → records G p (z y) u L → Apart E.toCut L.toCut := by
  have h₀ := (apart_iff G p (z x) v u C D h k).mpr (disjoint C D ha)
  apply (nearby hz (apart_open G p v u) h₀).mono
  intro y hy E L he hl
  exact Divisor.apart ((apart_iff G p (z y) v u E L he hl).mp hy)

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
