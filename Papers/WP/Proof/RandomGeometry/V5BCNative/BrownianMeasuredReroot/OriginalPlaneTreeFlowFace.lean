import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwapCompare

/-! Face potentials on the actual finite quadrangulation. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)

abbrev Face := Quotient (Equiv.Perm.SameCycle.setoid (c.facePermutation p))

def face (d : Dart n) : Face c p := ⟦d⟧

theorem face_rotate (d : Dart n) : face c p (c.vertexRotation p d) = face c p (dartFlip d) := by
  have hh : c.facePermutation p (dartFlip d) = c.vertexRotation p d := by
    change c.vertexRotation p (dartFlip (dartFlip d)) = _
    exact congrArg _ ((dartFlip : Equiv.Perm (Dart n)).left_inv d)
  rw [← hh]
  apply Quotient.sound
  exact (Equiv.Perm.SameCycle.refl _ _).apply_left

private def fromFace (v : Face c p × Fin 4) : Dart n :=
  ((c.facePermutation p : Dart n → _)^[v.2.val]) v.1.out

private theorem fromFace_onto : Function.Surjective (fromFace c p) := by
  intro d
  let a := face c p d
  have h : (c.facePermutation p).SameCycle a.out d := Quotient.exact a.out_eq
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hi
  refine ⟨(a, ⟨i % 4, Nat.mod_lt i (by norm_num)⟩), ?_⟩
  let f : Dart n → _ := c.facePermutation p
  have ht (x : Dart n) (j : ℕ) : (f^[4 * j]) x = x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, (c.facePermutation_exact_four p x).1, ih]
  change (f^[i % 4]) a.out = d
  rw [← hi, ← Nat.mod_add_div i 4, Function.iterate_add_apply, ht]
  simp [f]

theorem face_count {m : ℕ} (hn : n = 2 * m) : m ≤ Nat.card (Face c p) := by
  have h := Nat.card_le_card_of_surjective _ (fromFace_onto c p)
  simp only [Dart, Nat.card_prod, Nat.card_fin,
    show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]] at h
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
