import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedExceptional

/-! One-step étale atlas construction and the exact residual boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

open StableMarkedFamilyOver NodalFreshMark

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g m n : ℕ} {ι κ : Type}

/-- In a single geometric fibre every mark belongs to an exceptional
trivalent rational component for its deletion. -/
def AllExceptional (D : M g (m + 1)) (x : D.base) : Prop :=
  ∃ (K : Type) (_hK : Field K) (_ha : IsAlgClosed K) (_hc : CharZero K)
    (y : Spec (CommRingCat.of K) ⟶ D.base), y (IsLocalRing.closedPoint K) = x ∧
      ∀ k, ExceptionalAt D.family k y

theorem allExceptional_iff (hr : 2 < 2 * g + m) (D : M g (m + 1)) (x : D.base) :
    AllExceptional D x ↔ BoundaryAt D Fin.succAboveEmb x := by
  constructor
  · rintro ⟨K, hK, ha, hc, y, hy, he⟩
    exact ⟨K, hK, ha, y, hy, fun k => (not_at_iff_exceptional D.family k y hr).mpr (he k)⟩
  · rintro ⟨K, hK, ha, y, hy, he⟩
    let hc : CharZero K := charZero_of_injective_ringHom
      (Spec.preimage (y ≫ D.ground)).hom.injective
    exact ⟨K, hK, ha, hc, y, hy, fun k => (not_at_iff_exceptional D.family k y hr).mp (he k)⟩

/-- The charts obtained by placing one disjoint smooth mark, in all orders,
miss exactly the closed locus where all marks lie on exceptional components. -/
theorem one_step_outside (hr : 2 < 2 * g + m) (Y : ι → M g m)
    [∀ k, LocallyOfFinitePresentation (Y k).ground] (hy : chartAtlas Y) :
    ∃ Z : Fin (m + 1) × ι → M g (m + 1),
      (∀ k, LocallyOfFinitePresentation (Z k).ground) ∧ Outside Z AllExceptional := by
  classical
  have h := succ Y _ (start Y hy)
  choose Z hZ using fun k : Fin (m + 1) => h.any k.succAboveEmb
  refine ⟨fun b => Z b.1 b.2, fun b => (hZ b.1).presented b.2, ?_⟩
  have he : @AllExceptional g m = fun D => BoundaryAt D Fin.succAboveEmb := by
    funext D x
    exact propext (allExceptional_iff hr D x)
  rw [he]
  exact outside_of_atlases Fin.succAboveEmb Z hZ (by omega)

theorem allExceptional_closed (hr : 2 < 2 * g + m) (Y : ι → M g m)
    [∀ k, LocallyOfFinitePresentation (Y k).ground] (hy : chartAtlas Y)
    (D : M g (m + 1)) : IsClosed {x : D.base | AllExceptional D x} := by
  obtain ⟨_, _, h⟩ := one_step_outside hr Y hy
  exact h.closed D

/-- Extra charts have to cover only the excluded points, while being
étale against all test objects. -/
def CoversBoundary (Y : κ → M g n) (bad : (D : M g n) → D.base → Prop) : Prop :=
  ∀ X : M g n, ∃ (P : κ → Scheme.{0})
    (C : ∀ k, MarkedChartSpan X.ground (Y k).ground X.family (Y k).family (P k)),
    (∀ k, (C k).Universal) ∧ (∀ k, Etale (C k).left) ∧
      ∀ x : X.base, bad X x → ∃ (k : κ) (z : P k), (C k).left z = x

theorem Outside.complete {Z : ι → M g n} {Y : κ → M g n}
    {bad : (D : M g n) → D.base → Prop} (hz : Outside Z bad) (hy : CoversBoundary Y bad) :
    chartAtlas (Sum.elim Z Y) := by
  intro D
  obtain ⟨P, C, hu, he, hx⟩ := hz D
  obtain ⟨Q, E, hv, hf, hb⟩ := hy D
  let R := Sum.elim P Q
  let A (a : ι ⊕ κ) :
      MarkedChartSpan D.ground ((Sum.elim Z Y) a).ground D.family
        ((Sum.elim Z Y) a).family (R a) := by
    cases a with
    | inl k => exact C k
    | inr k => exact E k
  refine ⟨R, A, ?_, ?_, ?_⟩
  · rintro (k | k)
    · exact hu k
    · exact hv k
  · rintro (k | k)
    · exact he k
    · exact hf k
  · intro x
    by_cases h : bad D x
    · obtain ⟨k, z, hz'⟩ := hb x h
      exact ⟨.inr k, z, hz'⟩
    · obtain ⟨k, z, hz'⟩ := (hx x).mpr h
      exact ⟨.inl k, z, hz'⟩

/-- The full inductive step requires only étale charts through fibres
where every one-mark deletion is unstable. -/
theorem one_step_chartAtlas (hr : 2 < 2 * g + m) (Y : ι → M g m)
    [∀ k, LocallyOfFinitePresentation (Y k).ground] (hy : chartAtlas Y)
    (W : κ → M g (m + 1)) (hw : CoversBoundary W AllExceptional) :
    ∃ Z : Fin (m + 1) × ι → M g (m + 1), chartAtlas (Sum.elim Z W) := by
  obtain ⟨Z, _, hz⟩ := one_step_outside hr Y hy
  exact ⟨Z, hz.complete hw⟩

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
