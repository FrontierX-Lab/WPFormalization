import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDegreeLifts

/-! Every point of the integral geometric fibre is rational, with no finiteness assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {D N Z : Scheme.{0}} {L : Type} [Field L] [IsAlgClosed L]
local notation "ℓ" => Spec (CommRingCat.of L)

omit [IsAlgClosed L] in
theorem integral_closed (p : Z ⟶ ℓ) [IsIntegralHom p] (z : Z) :
    IsClosed ({z} : Set Z) := by
  let : IsAffine Z := isAffine_of_isAffineHom p
  let q := Spec.preimage (Z.isoSpec.inv ≫ p)
  have hq : q.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, Spec.map_preimage]
    infer_instance
  let x := Z.isoSpec.hom z
  have hx : IsClosed ({x} : Set (Spec Γ(Z, ⊤))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
      (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap q.hom hq x.asIdeal
        (Ideal.isMaximal_of_isPrime _))
  have he : Z.isoSpec.hom ⁻¹' ({x} : Set (Spec Γ(Z, ⊤))) = ({z} : Set Z) := by
    ext t
    exact Z.isoSpec.hom.isOpenEmbedding.injective.eq_iff
  rw [← he]
  exact hx.preimage Z.isoSpec.hom.continuous

theorem integral_point (p : Z ⟶ ℓ) [IsIntegralHom p] (z : Z) :
    ∃ r : ℓ ⟶ Z, r ≫ p = 𝟙 _ ∧ r (IsLocalRing.closedPoint L) = z := by
  let u := Z.fromSpecResidueField z
  let : IsClosedImmersion u := isClosed_singleton_iff_isClosedImmersion.mp (integral_closed p z)
  let e := Spec.preimage (u ≫ p)
  have : IsIso e := by
    rw [ConcreteCategory.isIso_iff_bijective]
    apply IsAlgClosed.ringHom_bijective_of_isIntegral
    rw [← IsIntegralHom.SpecMap_iff, Spec.map_preimage]
    infer_instance
  refine ⟨Spec.map (inv e) ≫ u, ?_, ?_⟩
  · have he : Spec.map e = u ≫ p := Spec.map_preimage _
    rw [Category.assoc, ← he, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id]
  simp [u]

theorem count_fibre [CharZero L] (j : N ⟶ D) [IsIntegralHom j]
    (U : D.Opens) (hU : IsAffineOpen U) (d : ℕ)
    (h : letI := (j.app U).hom.toAlgebra
         ∀ x : Γ(N, j ⁻¹ᵁ U), ∃ t : Polynomial Γ(D, U),
           t.Monic ∧ t.natDegree ≤ d ∧ Polynomial.aeval x t = 0)
    (y : ℓ ⟶ D) (hy : Set.range y ⊆ U) :
    Finite ↥(pullback j y) ∧ Nat.card ↥(pullback j y) ≤ d := by
  choose s hs hx using integral_point (pullback.snd j y)
  let p (z) := s z ≫ pullback.fst j y
  have hp (z) : p z ≫ j = y := by
    dsimp only [p]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  have hi : Function.Injective p := by
    intro a b hab
    have e : s a = s b := pullback.hom_ext hab ((hs a).trans (hs b).symm)
    rw [← hx a, ← hx b, e]
  exact count_lifts j U hU d h y hy p hp hi


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
