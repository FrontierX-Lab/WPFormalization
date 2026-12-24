import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDegreePoints

/-! The bound descends from the algebraic closure to any field-valued fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {D N Z : Scheme.{0}} {L : Type} [Field L]
local notation "ℓ" => Spec (CommRingCat.of L)
local notation "K" => AlgebraicClosure L
local notation "η" => Spec.algebraMap L (K)

theorem closed_lift (p : Z ⟶ ℓ) [IsIntegralHom p] (z : Z) :
    ∃ r : Spec (CommRingCat.of (K)) ⟶ Z, r ≫ p = η ∧ r (IsLocalRing.closedPoint (K)) = z := by
  let u := Z.fromSpecResidueField z
  let : IsClosedImmersion u := isClosed_singleton_iff_isClosedImmersion.mp (integral_closed p z)
  let e := Spec.preimage (u ≫ p)
  let _ := e.hom.toAlgebra
  have he : e.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, Spec.map_preimage]
    infer_instance
  have : Algebra.IsIntegral L (Z.residueField z) := ⟨he⟩
  let f : Z.residueField z →ₐ[L] (K) := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom f.toRingHom) ≫ u, ?_, ?_⟩
  · have hu : Spec.map e = u ≫ p := Spec.map_preimage _
    rw [Category.assoc, ← hu, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext f.commutes))
  rw [Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply z _

theorem count_any_fibre [CharZero L] (j : N ⟶ D) [IsIntegralHom j]
    (U : D.Opens) (hU : IsAffineOpen U) (d : ℕ)
    (h : letI := (j.app U).hom.toAlgebra
         ∀ x : Γ(N, j ⁻¹ᵁ U), ∃ t : Polynomial Γ(D, U),
           t.Monic ∧ t.natDegree ≤ d ∧ Polynomial.aeval x t = 0)
    (y : ℓ ⟶ D) (hy : Set.range y ⊆ U) :
    Finite ↥(pullback j y) ∧ Nat.card ↥(pullback j y) ≤ d := by
  let p := pullback.snd j y
  let r := pullback.fst j y
  choose s hs hx using closed_lift p
  let t (z) := s z ≫ r
  have ht (z) : t z ≫ j = η ≫ y := by
    dsimp only [t, r]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs]
  have hi : Function.Injective t := by
    intro a b hab
    have e : s a = s b := pullback.hom_ext hab ((hs a).trans (hs b).symm)
    rw [← hx a, ← hx b, e]
  exact count_lifts j U hU d h ((η) ≫ y) (fun _ h' => hy (Set.range_comp_subset_range _ _ h'))
    t ht hi


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
