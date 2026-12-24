import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Papers.WP.Proof.AlgebraicGeometry.ActualDirectLimitFlat

/-! The degree-zero homogeneous localization uses only arbitrarily high graded pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open HomogeneousLocalization

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (grade : ℕ → Submodule R A) [GradedRing grade] [Algebra R (grade 0)]
    {s : A} {d : ℕ} (hs : s ∈ grade d) (N : ℕ)

private abbrev Piece (degree n : ℕ) := grade ((N + n) • degree)
private abbrev Away := HomogeneousLocalization.Away grade s

private abbrev awayAlgebra : Algebra R (Away (s := s) grade) :=
  ((algebraMap (grade 0) (Away (s := s) grade)).comp (algebraMap R (grade 0))).toAlgebra

private def transition (i j : ℕ) (h : i ≤ j) :
    Piece grade N d i →ₗ[R] Piece grade N d j where
  toFun a := ⟨(a : A) * s ^ (j - i), by
    have hDeg : (N + i) • d + (j - i) • d = (N + j) • d := by
      rw [← add_nsmul, Nat.add_assoc, Nat.add_sub_of_le h]
    change (a : A) * s ^ (j - i) ∈ grade ((N + j) • d)
    rw [← hDeg]
    exact SetLike.mul_mem_graded (A := grade) a.property (SetLike.pow_mem_graded (j - i) hs)⟩
  map_add' a b := Subtype.ext (add_mul (a : A) (b : A) (s ^ (j - i)))
  map_smul' r a := Subtype.ext (smul_mul_assoc r (a : A) (s ^ (j - i)))

private instance :
    DirectedSystem (fun i => ↥(Piece grade N d i)) (transition grade hs N · · ·) where
  map_self i a := Subtype.ext (by simp [transition])
  map_map k j i hij hjk a := Subtype.ext (by
    change (a : A) * s ^ (j - i) * s ^ (k - j) = (a : A) * s ^ (k - i)
    have hSub : j - i + (k - j) = k - i := by omega
    rw [mul_assoc, ← pow_add, hSub])

private def frac (hR : ∀ r, ((algebraMap R (grade 0) r : grade 0) : A) = algebraMap R A r)
    (i : ℕ) :
    letI := awayAlgebra (R := R) (s := s) grade
    Piece grade N d i →ₗ[R] Away (s := s) grade := by
  letI := awayAlgebra (R := R) (s := s) grade
  refine { toFun := fun a => HomogeneousLocalization.Away.mk grade hs (N + i) a a.property
           map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.val_mk,
      Submodule.coe_add, Localization.add_mk_self]
  · intro r a
    apply HomogeneousLocalization.val_injective
    have hMap : HomogeneousLocalization.val (algebraMap R (Away (s := s) grade) r) =
        Localization.mk (algebraMap R A r) (1 : Submonoid.powers s) := by
      change Localization.mk ((algebraMap R (grade 0) r : grade 0) : A) 1 = _
      rw [hR r]
    rw [Algebra.smul_def, HomogeneousLocalization.val_mul, RingHom.id_apply, hMap,
      HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk]
    simp only [Submodule.coe_smul, Algebra.smul_def, Localization.mk_mul, one_mul]

omit [Algebra R (grade 0)] in
private theorem frac_extend (i j : ℕ) (h : i ≤ j) (a : Piece grade N d i) :
    HomogeneousLocalization.Away.mk grade hs (N + j) ((transition grade hs N i j h a : _): A)
      (transition grade hs N i j h a).property =
    HomogeneousLocalization.Away.mk grade hs (N + i) a a.property := by
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  change 1 * (s ^ (N + i) * ((a : A) * s ^ (j - i))) = 1 * (s ^ (N + j) * a)
  have hj : N + i + (j - i) = N + j := by omega
  rw [← hj, pow_add]
  ring

section
include hs

set_option maxHeartbeats 3500000 in
-- The same homogeneous fractions occur at every large denominator.
/-- If sufficiently large graded pieces are flat over the ground, every
chart obtained by inverting an element of positive degree is flat over the ground. -/
theorem homogeneousLocalization_flat_of_eventuallyFlat
    (hd : 0 < d)
    (hR : ∀ r, ((algebraMap R (grade 0) r : grade 0) : A) = algebraMap R A r)
    (hFlat : ∀ n, N ≤ n → Module.Flat R (grade n)) :
    letI := awayAlgebra (R := R) (s := s) grade
    Module.Flat R (Away (s := s) grade) := by
  let : Algebra R (Away (s := s) grade) := awayAlgebra grade
  let t := transition grade hs N
  let C := Module.DirectLimit (fun i => ↥(Piece grade N d i)) t
  let e : C →ₗ[R] Away (s := s) grade := Module.DirectLimit.lift _ _ _ _ (frac grade hs N hR)
    (frac_extend grade hs N)
  have hC : Module.Flat R C := moduleFlat_directLimit t (fun i => hFlat _ (by
    change N ≤ (N + i) * d
    exact (Nat.le_add_right N i).trans (Nat.le_mul_of_pos_right _ hd)))
  have hSurj : Function.Surjective e := by
    intro x
    obtain ⟨i, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective grade hs x
    let a' : Piece grade N d i := ⟨s ^ N * a, by
      change s ^ N * a ∈ grade ((N + i) • d)
      rw [add_nsmul]
      exact SetLike.mul_mem_graded (A := grade) (SetLike.pow_mem_graded N hs) ha⟩
    refine ⟨Module.DirectLimit.of _ _ _ t i a', ?_⟩
    change Module.DirectLimit.lift _ _ _ _ (frac grade hs N hR) _
      (Module.DirectLimit.of _ _ _ t i a') = _
    rw [Module.DirectLimit.lift_of]
    apply HomogeneousLocalization.val_injective
    simp only [frac, LinearMap.coe_mk, AddHom.coe_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    change 1 * (s ^ i * (s ^ N * a)) = 1 * (s ^ (N + i) * a)
    rw [pow_add]
    ring
  have hInj : Function.Injective e := by
    intro x y h
    obtain ⟨i, a, b, ha, hb⟩ := Module.DirectLimit.exists_of₂ x y
    rw [← ha, ← hb] at h
    change (Module.DirectLimit.lift _ _ _ _ (frac grade hs N hR) _) _ =
      (Module.DirectLimit.lift _ _ _ _ (frac grade hs N hR) _) _ at h
    rw [Module.DirectLimit.lift_of, Module.DirectLimit.lift_of] at h
    have hv := congrArg HomogeneousLocalization.val h
    simp only [frac, LinearMap.coe_mk, AddHom.coe_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
    obtain ⟨⟨_, k, rfl⟩, hv⟩ := hv
    change s ^ k * (s ^ (N + i) * (a : A)) = s ^ k * (s ^ (N + i) * (b : A)) at hv
    let m := k + (N + i)
    have hi : i ≤ i + m := Nat.le_add_right i m
    have hEq : t i (i + m) hi a = t i (i + m) hi b := by
      apply Subtype.ext
      change (a : A) * s ^ (i + m - i) = (b : A) * s ^ (i + m - i)
      rw [Nat.add_sub_cancel_left, show m = k + (N + i) from rfl, pow_add]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hv
    rw [← ha, ← hb]
    calc
      _ = Module.DirectLimit.of R ℕ _ t (i + m) (t i (i + m) hi a) :=
        (Module.DirectLimit.of_f (R := R) (f := t) (hij := hi) (x := a)).symm
      _ = Module.DirectLimit.of R ℕ _ t (i + m) (t i (i + m) hi b) := congrArg _ hEq
      _ = _ := Module.DirectLimit.of_f (R := R) (f := t) (hij := hi) (x := b)
  let _ : Module.Flat R C := hC
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective e ⟨hInj, hSurj⟩).symm

end

end WP.AlgebraicGeometry
