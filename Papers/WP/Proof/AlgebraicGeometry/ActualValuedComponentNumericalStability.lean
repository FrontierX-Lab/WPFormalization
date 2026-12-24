import Papers.WP.Proof.AlgebraicGeometry.ActualValuedComponentSpecialLifts
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableNumericalStability

/-! Three distinct marks or component intersections imply numerical stability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))

private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
private abbrev E := actualGenericStalkNormalization_componentsIso e q
private abbrev jX (j : Fin (n + 1)) :=
  Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e


def ThreeSpecial {K : Type} [Field K] {X : Scheme.{0}} {m : ℕ}
    (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) : Prop :=
  ∀ Z ∈ irreducibleComponents X, ∃ a : Fin 3 → X, Function.Injective a ∧
    ∀ i, a i ∈ Z ∧ ((∃ k, s k (IsLocalRing.closedPoint K) = a i) ∨
      ∃ W ∈ irreducibleComponents X, W ≠ Z ∧ a i ∈ W)

theorem three_special_card (hMark : ∀ k, s k ≫ q = 𝟙 _)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (h : ThreeSpecial s)
    (j : Fin (n + 1)) : 3 ≤ Nat.card (originalNormalizedSpecialPoints q e s j) := by
  let : Finite ↥(actualNormalizedComponentSpecialDivisor q e s j hMark) :=
    actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  let P := ↥(originalNormalizedSpecialPoints q e s j)
  let _ : Finite P := Finite.of_equiv _ (actualNormalizedComponentSpecialDivisor_pointEquiv
    q e s j hMark hNodal hDim)
  let b : P → X := fun p => (p.val ≫ toCurve e j) (IsLocalRing.closedPoint K)
  obtain ⟨a,ha,hx⟩ := h _ (e j).property
  have hb (i : Fin 3) : ∃ p, b p = a i := by
    obtain ⟨hi, ⟨k,hk⟩|⟨W,hW,hne,hw⟩⟩ := hx i
    · obtain ⟨p,hp⟩ := marked_lift q e s hMark j k (hk.symm ▸ hi)
      exact ⟨p, (congrArg (fun t => t (IsLocalRing.closedPoint K)) hp).trans hk⟩
    · obtain ⟨k,hk⟩ := e.surjective ⟨W,hW⟩
      have hv : (e k).val = W := congrArg Subtype.val hk
      have hj : j ≠ k := by rintro rfl; exact hne hv.symm
      exact branch_lift q e s hNodal hDim j hi
        (actualDistinctCurveComponents_inter_subset_singular q e j k hj ⟨hi, hv.symm ▸ hw⟩)
  choose p hp using hb
  have hinj : Function.Injective p := fun i k he =>
    ha ((hp i).symm.trans ((congrArg b he).trans (hp k)))
  exact (Nat.card_fin 3).symm.le.trans (Nat.card_le_card_of_injective p hinj)

theorem three_special_numerical (hMark : ∀ k, s k ≫ q = 𝟙 _)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (h : ThreeSpecial s) :
    ActualNodalMarkedNumericalStability q e s :=
  fun j => lt_of_lt_of_le (show 2 < 3 from by decide)
    ((three_special_card q e s hMark hNodal hDim h j).trans (Nat.le_add_left _ _))

end WP.AlgebraicGeometry.MarkedCurves.SepTree
