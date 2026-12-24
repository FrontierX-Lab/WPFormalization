import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDualExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineBaseChange

/-! Stability of the two infinite polynomial bases under first-order perturbations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation

theorem perturb {R M ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis ι R M) {e : R} (hs : e * e = 0) (z : ι → M) :
    ∃ b' : Basis ι R M, ∀ i, b' i = b i + e • z i := by
  let a := b.constr R z
  let f := LinearMap.id (R := R) (M := M) + e • a
  let g := LinearMap.id (R := R) (M := M) - e • a
  have hfg : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change x - e • a x + e • a (x - e • a x) = x
    rw [map_sub, map_smul, smul_sub, smul_smul, hs, zero_smul, sub_zero, sub_add_cancel]
  have hgf : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change x + e • a x - e • a (x + e • a x) = x
    rw [map_add, map_smul, smul_add, smul_smul, hs, zero_smul, add_zero, add_sub_cancel_right]
  refine ⟨b.map (LinearEquiv.ofLinearMap f g hfg hgf), fun i => ?_⟩
  rw [Basis.map_apply]
  change b i + e • (b.constr R z) (b i) = _
  rw [Basis.constr_basis]

open TrivSqZeroExt
open scoped DualNumber
variable {K : Type} [Field K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K[ε])}
    {j : Y ⟶ X} (H : IsPullback j p q (Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))))

open WP.AlgebraicGeometry.MarkedCurves.SocleCover
variable {U V : X.Opens} (hu : IsAffineOpen U)

theorem expand_basis {ι : Type} (g : (Γ(X, U))[ε]) (x : ι → (Γ(X, U))[ε])
    (b : ChartBasis q g.fst (fun t => (x t).fst)) :
    ChartBasis p (expand H hu g) (fun t => expand H hu (x t)) := by
  let _ : Algebra K[ε] Γ(Y, j ⁻¹ᵁ U) := (affineGroundConstants p (j ⁻¹ᵁ U)).hom.toAlgebra
  obtain ⟨a, ha⟩ := b.baseChange H hu
  let z (t : ι × ℕ) := j.app U ((x t.1) * g ^ t.2).snd
  obtain ⟨b', hb⟩ := perturb a (DualNumber.eps_mul_eps (R := K)) z
  refine ⟨b', fun t n => ?_⟩
  rw [hb, ha, ← map_pow (expand H hu), ← map_mul (expand H hu), expand_apply, fst_mul, fst_pow,
    map_mul, map_pow, Algebra.smul_def]
  exact congrArg (_ + ·) (mul_comm _ _)

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
