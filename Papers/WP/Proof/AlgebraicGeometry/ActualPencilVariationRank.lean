import Papers.WP.Proof.AlgebraicGeometry.ActualPencilVariationSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameDifference

/-! Dimension of the linearized pencil and primitive vector equations on an actual curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation

variable {K A D T : Type} [Field K] [CommRing A] [CommRing D] [CommRing T]
    [Algebra K A] [Algebra K D] [Algebra K T]
    (L : A →ₐ[K] T) (M : D →ₐ[K] T) (g : A)

variable {m h : ℕ}

def degree (m h : ℕ) (i : Fin m ⊕ Fin h) : ℕ := weight m h (some i)

def count (m h : ℕ) := m * (2 + m) + h * (3 + (m * 2 + h)) + (3 + (m * 2 + h))

theorem rank (c : Fin m ⊕ Fin h → T)
    (hs : ∀ i, Function.Surjective (jump L M g (degree m h i)))
    (hw : ∀ n, Nonempty (Basis (Monomial (weight m h) n) K (pairs L M g n))) :
    Module.Finite K (velocities L M g (degree m h) c) ∧
      finrank K (velocities L M g (degree m h) c) = count m h := by
  obtain ⟨e⟩ := split L M g (degree m h) c hs
  let _ (n : ℕ) : Module.Finite K (pairs L M g n) := .of_basis (hw n).some
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
  have hf (n : ℕ) : finrank K (pairs L M g n) = n + 1 + (m * n + h * (n - 1)) :=
    (finrank_eq_card_basis (hw n).some).trans (card_weight m h n)
  rw [← e.finrank_eq, finrank_prod, finrank_pi_fintype, Fintype.sum_sum_type]
  simp only [degree, weight, hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  unfold count
  ring

variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {C : Coordinates X}

local notation "U" => C.U
local notation "V" => C.V
local notation "W" => C.U ⊓ C.V

theorem frame_rank (B : AffineFrame q C (weight m h) none)
    (c : Fin m ⊕ Fin h → Γ(X, W)) :
    letI : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
    letI : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
    letI : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
    let F := velocities (affineGroundRestriction q (inf_le_left : W ≤ U))
      (affineGroundRestriction q (inf_le_right : W ≤ V)) C.g (degree m h) c
    Module.Finite K F ∧ finrank K F = count m h := by
  let _ : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  let _ : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  apply rank
  · have hd : ∀ i, weight m h i ≤ 2 := by
      rintro (_ | (i | i)) <;> simp [weight]
    intro i z
    have hi : 0 < degree m h i := by cases i <;> simp [degree, weight]
    obtain ⟨u, v, he⟩ := (B.difference hd).positive C.reciprocal _ hi (-z)
    refine ⟨(u, v), ?_⟩
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg he).trans (neg_neg _))
  · intro n
    obtain ⟨a, ha⟩ := B.basisU
    obtain ⟨b, hb⟩ := B.basisV
    exact window (d := weight m h) (affineGroundRestriction q (inf_le_left : W ≤ U))
      (affineGroundRestriction q (inf_le_right : W ≤ V)) C.g a ha b hb C.reciprocal B.match_on
      (C.affineU.isLocalization_of_eq_basicOpen C.g (homOfLE inf_le_left) C.basicU.symm)
      (C.affineV.isLocalization_of_eq_basicOpen C.f (homOfLE inf_le_right)
        ((inf_comm U V).trans C.basicV.symm)) n

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
