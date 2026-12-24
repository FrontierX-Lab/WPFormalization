import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedCommonPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedRelabel

/-! The joint image of all selected charts and its closed complement. -/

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

variable {g n m : ℕ} {ι α : Type}
    {i : Fin m ↪ Fin n} {Y : ι → M g n} (X : M g n)

/-- The étale comparisons with a configuration atlas miss exactly the points
where some geometric fibre fails the selected stability test. -/
theorem Atlas.comparisons (h : Atlas i Y) (hr : 2 < 2 * g + n) :
    ∃ (P : ι → Scheme.{0})
      (C : ∀ k, MarkedChartSpan X.ground (Y k).ground X.family (Y k).family (P k)),
      (∀ k, (C k).Universal) ∧ (∀ k, Etale (C k).left) ∧
        ∀ x : X.base, (∃ (k : ι) (z : P k), (C k).left z = x) ↔ ¬ MissesAt i X.family x := by
  classical
  obtain ⟨V, hv, he, hs⟩ := h.represents X.ground X.family hr
  let C (k : ι) := MarkedChartSpan.represented (hv k).some
  refine ⟨fun k => (V k).left, C, fun k => MarkedChartSpan.represented_universal (hv k).some,
    he, ?_⟩
  intro x
  constructor
  · rintro ⟨k, z, hz⟩ ⟨K, hK, hA, y, hy, hbad⟩
    have : Etale (C k).left := he k
    exact hbad (stable_of_image i (C k) (h.stable k) y ⟨z, hz.trans hy.symm⟩)
  · intro hn
    let v := X.base.fromSpecResidueField x
    have hv : StaysStable i (cartesianStableFamily X.family v) := by
      intro K hK hA y
      apply (at_pullback_iff i X.family v y).mpr
      exact not_not.mp (fun h => hn ⟨K, hK, hA, y ≫ v, X.base.fromSpecResidueField_apply x _, h⟩)
    have hx : x ∈ Set.range v := ⟨IsLocalRing.closedPoint (X.base.residueField x),
      X.base.fromSpecResidueField_apply x _⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp ((hs v).mp hv hx)
    exact ⟨k, hk⟩

variable (l : α → (Fin m ↪ Fin n))

/-- The excluded fibres are exactly the ones where no listed selection works. -/
def BoundaryAt (x : X.base) : Prop :=
  ∃ (K : Type) (_hK : Field K) (_ha : IsAlgClosed K) (y : Spec (CommRingCat.of K) ⟶ X.base),
    y (IsLocalRing.closedPoint K) = x ∧ ∀ a, ¬ At (l a) X.family y

/-- Universal étale comparisons over the exact complement of a predicate on test points. -/
def Outside (Y : ι → M g n) (bad : (D : M g n) → D.base → Prop) : Prop :=
  ∀ X : M g n, ∃ (P : ι → Scheme.{0})
    (C : ∀ k, MarkedChartSpan X.ground (Y k).ground X.family (Y k).family (P k)),
    (∀ k, (C k).Universal) ∧ (∀ k, Etale (C k).left) ∧
      ∀ x : X.base, (∃ (k : ι) (z : P k), (C k).left z = x) ↔ ¬ bad X x

theorem Outside.closed {bad : (D : M g n) → D.base → Prop} (h : Outside Y bad) :
    IsClosed {x : X.base | bad X x} := by
  obtain ⟨P, C, _, he, hx⟩ := h X
  rw [← isOpen_compl_iff, show {x : X.base | bad X x}ᶜ = ⋃ k, Set.range (C k).left by
    ext x
    rw [Set.mem_iUnion]
    exact (hx x).symm]
  exact isOpen_iUnion fun k => (C k).left.isOpenMap.isOpen_range

/-- Combining finitely many selections leaves precisely the simultaneous
geometric failure locus. The comparisons are étale on the whole test scheme. -/
theorem outside_of_atlases [Finite α] (Z : α → ι → M g n)
    (h : ∀ a, Atlas (l a) (Z a)) (hr : 2 < 2 * g + n) :
    Outside (fun b : α × ι => Z b.1 b.2) (fun D => BoundaryAt D l) := by
  classical
  intro D
  choose P C hu he hx using fun a => (h a).comparisons D hr
  refine ⟨fun b => P b.1 b.2, fun b => C b.1 b.2,
    fun b => hu b.1 b.2, fun b => he b.1 b.2, ?_⟩
  intro x
  constructor
  · rintro ⟨⟨a, k⟩, z, hz⟩ ⟨K, hk, ha, y, hy, hbad⟩
    exact (hx a x).mp ⟨k, z, hz⟩ ⟨K, hk, ha, y, hy, hbad a⟩
  · intro hn
    have hex : ∃ a, ¬ MissesAt (l a) D.family x := by
      by_contra! hmiss
      exact hn (exists_common_miss D.family l x hmiss)
    obtain ⟨a, ha⟩ := hex
    obtain ⟨k, z, hz⟩ := (hx a x).mpr ha
    exact ⟨⟨a, k⟩, z, hz⟩

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
