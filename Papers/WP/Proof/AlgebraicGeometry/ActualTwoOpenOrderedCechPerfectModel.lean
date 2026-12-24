import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenOrderedCechDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoTermProjectiveComplexModel
import Mathlib.Algebra.Homology.Embedding.Extend

/-! The exact two-open difference splitting yields the finite
projective comparison required by the original ordered Čech API. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] {X : TopCat.{0}}
  (F : TopCat.Sheaf (ModuleCat.{0} R) X) (U : Bool → Opens X)

private abbrev C := actualFiniteOrderedCechComplex F (actualTwoOpenOrderedCover U)
private abbrev j := ComplexShape.embeddingUpNat
private abbrev Cint := (C F U).extend j

private abbrev E (n : ℕ) : (Cint F U).X (n : ℤ) ≃ₗ[R] (C F U).X n :=
  ((C F U).extendXIso j (show j.f n = (n : ℤ) from rfl)).toLinearEquiv

private theorem Cint_bounded (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) :
    IsZero ((Cint F U).X n) := by
  by_cases h : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = n := ⟨n.toNat, by omega⟩
    let : Subsingleton ((C F U).X k) :=
      actualFiniteOrderedCechComplex_bounded F (actualTwoOpenOrderedCover U) k (by omega)
    exact ModuleCat.isZero_iff_subsingleton.mpr ((E F U k).injective.subsingleton)
  · exact (C F U).isZero_extend_X j n (fun k hk => by
      change (k : ℤ) = n at hk
      omega)

private theorem Cint_d_apply (x : (Cint F U).X 0) :
    E F U 1 ((Cint F U).d 0 1 x) = (C F U).d 0 1 (E F U 0 x) := by
  have h := (C F U).extend_d_eq j (show j.f 0 = 0 from rfl) (show j.f 1 = 1 from rfl)
  rw [show (Cint F U).d 0 1 = ((C F U).extendXIso j (show j.f 0 = 0 from rfl)).hom ≫
      (C F U).d 0 1 ≫ ((C F U).extendXIso j (show j.f 1 = 1 from rfl)).inv from h]
  exact (E F U 1).apply_symm_apply _

set_option maxHeartbeats 1150000 in
-- Retain both physical ordered cochain terms through the extension by zero.
/-- A split identity and finite projective remainder of the original
two-open difference give the bounded finite projective model of the
actual ordered Čech complex over the same coefficient ring. -/
theorem actualTwoOpenOrderedCech_exists_finiteProjectiveModel
    {T A B : ModuleCat.{0} R} [Module.Finite R A] [Module.Projective R A]
    [Module.Finite R B] [Module.Projective R B] (d : A →ₗ[R] B)
    (e₀ : (F.obj.obj (op (U false)) × F.obj.obj (op (U true))) ≃ₗ[R] (T × A))
    (e₁ : F.obj.obj (op (U false ⊓ U true)) ≃ₗ[R] (T × B))
    (he : ∀ x, e₁ (actualTwoOpenDifference F U x) =
      ((LinearMap.id : T →ₗ[R] T).prodMap d) (e₀ x)) :
    ∃ (P : CochainComplex (ModuleCat.{0} R) ℤ) (model : P ⟶ Cint F U),
      QuasiIso model ∧ (∀ n : ℤ, 2 ≤ n → Subsingleton (P.X n)) ∧
      (∀ n, Module.Finite R (P.X n)) ∧ (∀ n, Module.Projective R (P.X n)) := by
  let g₀ := (E F U 0).trans ((actualTwoOpenOrderedCech_zeroEquiv F U).trans e₀)
  let g₁ := (E F U 1).trans ((actualTwoOpenOrderedCech_oneEquiv F U).trans e₁)
  let d' := (LinearMap.id : T →ₗ[R] T).prodMap d
  have hg (x : (Cint F U).X 0) : g₁ ((Cint F U).d 0 1 x) = d' (g₀ x) := by
    change e₁ (actualTwoOpenOrderedCech_oneEquiv F U
      (E F U 1 ((Cint F U).d 0 1 x))) = d' (e₀
        (actualTwoOpenOrderedCech_zeroEquiv F U (E F U 0 x)))
    rw [Cint_d_apply, actualTwoOpenOrderedCech_differential]
    exact he _
  have hg' (x : T × A) : (Cint F U).d 0 1 (g₀.symm x) = g₁.symm (d' x) := by
    apply g₁.injective
    rw [hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let iso := actualTwoTermCochain_isoOfConcentrated
    (A := ModuleCat.of R (T × A)) (B := ModuleCat.of R (T × B))
    d' (Cint F U) (Cint_bounded F U) g₀.symm g₁.symm hg'
  let model := (actualTwoTermCochain_splitHomotopyEquiv (T := T) d).hom ≫ iso.hom
  refine ⟨actualTwoTermCochain d, model, ?_,
    actualTwoTermCochain_bounded d, fun n => (actualTwoTermCochain_finiteProjective d n).1,
      fun n => (actualTwoTermCochain_finiteProjective d n).2⟩
  dsimp only [model]
  infer_instance

end WP.AlgebraicGeometry.AffineH1
