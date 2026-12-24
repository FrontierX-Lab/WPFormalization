import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDegreeArbitraryField

/-! One bound for all field-valued fibres of the actual integral cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K


variable [Algebra ℂ R]

set_option maxHeartbeats 1300000 in
-- Take a finite subcover by nonempty affine charts and the maximum of the local degrees.
theorem degree_bound [IsIntegral D] [IsIntegral Y]
    {u : Y ⟶ D} {q : Y ⟶ k} {p : D ⟶ V} [Flat p] [QuasiCompact p]
    (h : IsPullback u q p (η)) (hc : SepTree.Charts p)
    (f : X ⟶ Y) [IsFinite f] [Flat f] (i : X ⟶ N) [QuasiCompact i]
    (j : N ⟶ D) [IsIntegralHom j] (he : i ≫ j = f ≫ u) (hi : i.ker = ⊥) :
    ∃ d : ℕ, ∀ (L : Type) [Field L] (y : Spec (CommRingCat.of L) ⟶ D),
      Finite ↥(pullback j y) ∧ Nat.card ↥(pullback j y) ≤ d := by
  classical
  let : CompactSpace ↥D := QuasiCompact.compactSpace_of_compactSpace p
  choose U hU hx _ using fun x : D =>
    exists_isAffineOpen_mem_and_subset (U := (⊤ : D.Opens)) (x := x) (by simp)
  have hn (x : D) : Nonempty (U x) := ⟨x, hx x⟩
  have hcl (x : D) : IsIntegrallyClosed Γ(D, U x) := target_normal hc _ (hU x)
  choose d hd using fun x => uniform_chart_degree h f i j he hi (U x) (hU x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (U x : Set D)) (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s.sup d, ?_⟩
  intro L _ y
  let ρ := Spec.preimage (y ≫ p ≫ Spec.algebraMap ℂ R)
  let _ := ρ.hom.toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (R := ℂ) ρ.hom.injective
  obtain ⟨x, hx'⟩ := Set.mem_iUnion.mp
    (hs (Set.mem_univ (y (IsLocalRing.closedPoint L))))
  obtain ⟨hxs, hxy⟩ := Set.mem_iUnion.mp hx'
  have hy : Set.range y ⊆ U x := by
    rintro _ ⟨z, rfl⟩
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint L)]
  obtain ⟨hf, hle⟩ := count_any_fibre j _ (hU x) _ (hd x) y hy
  exact ⟨hf, hle.trans (Finset.le_sup hxs)⟩


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
