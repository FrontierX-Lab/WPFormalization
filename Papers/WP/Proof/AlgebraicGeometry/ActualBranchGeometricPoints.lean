import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedStableBranchedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteTypeDomainNormalizationAlgebra
import Mathlib.RingTheory.IntegralClosure.GoingDown

/-! Passing finite sets of geometric points to subrings and fraction fields. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

/-- Finitely many extensions of each geometric point to the given algebra. -/
def FiniteLifts (A B : Type) [CommRing A] [CommRing B] [Algebra A B] : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (g : A →+* L),
    {f : B →+* L | f.comp (algebraMap A B) = g}.Finite

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]

theorem FiniteLifts.restrict [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.Finite A B] (h : FiniteLifts B C) : FiniteLifts A C := by
  intro L _ _ g
  let _ := g.toAlgebra
  refine (Set.finite_iUnion fun f : B →ₐ[A] L => h L f.toRingHom).subset ?_
  intro t ht
  let e : B →ₐ[A] L :=
    { __ := t.comp (algebraMap B C)
      commutes' := fun a => by
        change t (algebraMap B C (algebraMap A B a)) = g a
        rw [← IsScalarTower.algebraMap_apply]
        exact DFunLike.congr_fun (show t.comp (algebraMap A C) = g from ht) a }
  exact Set.mem_iUnion.mpr ⟨e, rfl⟩

theorem FiniteLifts.finite_fraction [IsDomain A] [IsDomain B] [Algebra.IsIntegral A B]
    (h : FiniteLifts A B) (F E : Type) [Field F] [CharZero F] [Field E]
    [Algebra A F] [IsFractionRing A F] [Algebra B E] [IsFractionRing B E]
    [Algebra A E] [Algebra F E] [IsScalarTower A B E] [IsScalarTower A F E] :
    Module.Finite F E := by
  have : Algebra.IsIntegral F E := by
    have hi (b : B) : _root_.IsIntegral F (algebraMap B E b) :=
      ((Algebra.IsIntegral.isIntegral (R := A) b).algebraMap (B := E)).tower_top
    constructor
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B z
    rw [div_eq_mul_inv]
    exact (hi a).mul (hi b).inv
  let K := AlgebraicClosure F
  let g := (algebraMap F K).comp (algebraMap A F)
  let v (f : E →ₐ[F] K) := f.toRingHom.comp (algebraMap B E)
  have hv (f : E →ₐ[F] K) : (v f).comp (algebraMap A B) = g := by
    apply RingHom.ext
    intro x
    change f (algebraMap B E (algebraMap A B x)) = algebraMap F K (algebraMap A F x)
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A F E, f.commutes]
  have hinj : Function.Injective v := by
    intro f g₁ he
    have hh : f.toRingHom = g₁.toRingHom :=
      IsFractionRing.ringHom_ext (A := B) fun b => DFunLike.congr_fun he b
    exact AlgHom.ext fun x => DFunLike.congr_fun hh x
  have : Finite (E →ₐ[F] K) := Set.finite_univ_iff.mp
    ((h K g).of_injOn (f := v) (fun f _ => hv f) hinj.injOn)
  have : Nonempty (E →ₐ[F] K) := ⟨IsAlgClosed.lift⟩
  apply Module.finite_of_finrank_pos
  rw [← Field.finSepDegree_eq_finrank_of_isSeparable, Field.finSepDegree_eq_of_isAlgClosed F E K]
  exact Nat.card_pos


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
