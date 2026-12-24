import Papers.WP.Proof.AlgebraicGeometry.ActualStableExpansionChartComparison

/-! A joint étale atlas for the actual unmarked stack over locally
Noetherian tests induces one over the full one-marked stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ} {ι : Type}

/-- Universal comparison spans on every locally Noetherian test, with
jointly surjective étale projections and actual ordered markings. -/
def chartAtlas (Y : ι → M g n) : Prop :=
  ∀ X : M g n, ∃ (P : ι → Scheme.{0})
    (C : ∀ i, MarkedChartSpan X.ground (Y i).ground X.family (Y i).family (P i)),
    (∀ i, (C i).Universal) ∧ (∀ i, Etale (C i).left) ∧
      ∀ x : X.base, ∃ (i : ι) (z : P i), (C i).left z = x

variable (h : 2 < 2 * g) (Y : ι → M g 0)
  [∀ i, (Y i).base.IsSeparated] [∀ i, LocallyOfFiniteType (Y i).ground]

/-- Expanding the diagonal preserves an étale atlas. No smoothness
restriction is imposed on either stable family or on the retained point. -/
theorem chartAtlas_diagonalExpansion (hy : chartAtlas Y) :
    chartAtlas (fun i => (diagonalExpansion h (Y i)).left) := by
  intro X
  obtain ⟨P, C, hc, ht, hs⟩ := hy ((forgetPoint h).obj X)
  choose Q E he hf using fun i => diagonalExpansion_span h X (Y i)
  let _ (i : ι) : IsLocallyNoetherian (P i) := LocallyOfFiniteType.isLocallyNoetherian (C i).left
  let _ (i : ι) : IsLocallyNoetherian (Q i) := LocallyOfFiniteType.isLocallyNoetherian (E i).left
  choose f hl hr using fun i =>
    diagonalExpansion_span_iso h X (Y i) (C i) (E i) (hc i) (he i)
  refine ⟨Q, E, he, ?_, ?_⟩
  · intro i
    have hE : (E i).left = (f i).inv ≫ (C i).left := by
      rw [← hl i, Iso.inv_hom_id_assoc]
    rw [hE]
    infer_instance
  · intro x
    obtain ⟨i, z, hz⟩ := hs x
    refine ⟨i, (f i).hom z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hl]
    exact hz

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
