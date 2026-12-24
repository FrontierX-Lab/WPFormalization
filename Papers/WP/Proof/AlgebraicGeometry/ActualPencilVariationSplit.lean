import Papers.WP.Proof.AlgebraicGeometry.ActualPencilVariationWindow

/-! Split the linearized reciprocal and frame relations over the fixed curve. -/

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

variable {m h : ℕ} (d : Fin m ⊕ Fin h → ℕ) (c : Fin m ⊕ Fin h → T)

def jump (n : ℕ) : A × D →ₗ[K] T :=
  (L.toLinearMap.comp (LinearMap.fst K A D)) -
    (LinearMap.mulLeft K (L g ^ n)).comp (M.toLinearMap.comp (LinearMap.snd K A D))

theorem jump_zero (p : A × D) (n : ℕ) :
    jump L M g n p = 0 ↔ p ∈ pairs L M g n :=
  sub_eq_zero

abbrev Data (A D : Type) (m h : ℕ) := (A × D) × ((Fin m ⊕ Fin h) → A × D)

def reverse : (A × D) →ₗ[K] (A × D) :=
  (LinearMap.fst K A D).prod (-LinearMap.snd K A D)

@[simp] theorem reverse_twice (a : A × D) :
    reverse (K := K) (reverse (K := K) a) = a := by
  change (a.1, - -a.2) = a
  simp

def velocities : Submodule K (Data A D m h) where
  carrier := {p | reverse (K := K) p.1 ∈ pairs L M g 2 ∧
    ∀ i, jump L M g (d i) (p.2 i) = c i * L p.1.1}
  zero_mem' := ⟨by simp, fun i => by simp⟩
  add_mem' := by
    intro p q hp hq
    refine ⟨?_, ?_⟩
    · change reverse (K := K) (p.1 + q.1) ∈ _
      rw [map_add]
      exact Submodule.add_mem _ hp.1 hq.1
    · intro i
      change jump L M g (d i) (p.2 i + q.2 i) = c i * L (p.1.1 + q.1.1)
      rw [map_add, hp.2, hq.2, map_add, mul_add]
  smul_mem' := by
    intro k p hp
    refine ⟨?_, ?_⟩
    · change reverse (K := K) (k • p.1) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ _ hp.1
    · intro i
      change jump L M g (d i) (k • p.2 i) = c i * L (k • p.1.1)
      rw [map_smul, hp.2, map_smul, mul_smul_comm]

theorem split (hs : ∀ i, Function.Surjective (jump L M g (d i))) :
    Nonempty ((pairs L M g 2 × (∀ i, pairs L M g (d i))) ≃ₗ[K] velocities L M g d c) := by
  choose u hu using fun i => LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.mpr (hs i))
  have hw (i) (z) : jump L M g (d i) (u i z) = z := LinearMap.congr_fun (hu i) z
  let a (x : A × D) (i) := u i (c i * L x.1)
  let f : (pairs L M g 2 × (∀ i, pairs L M g (d i))) →ₗ[K] velocities L M g d c :=
    { toFun := fun p => ⟨(reverse (K := K) p.1.val, fun i => (p.2 i).val + a p.1.val i), by
        refine ⟨?_, fun i => ?_⟩
        · rw [reverse_twice]
          exact p.1.property
        · change jump L M g (d i) ((p.2 i).val + a p.1.val i) = c i * L p.1.val.1
          rw [map_add, (jump_zero L M g _ _).mpr (p.2 i).property, zero_add]
          exact hw i _⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        refine Prod.ext (map_add (reverse (K := K)) _ _) ?_
        funext i
        change (p.2 i).val + (q.2 i).val + a (p.1.val + q.1.val) i =
          _ + a p.1.val i + (_ + a q.1.val i)
        simp only [a, Prod.fst_add, map_add, mul_add]
        abel
      map_smul' := by
        intro k p
        apply Subtype.ext
        refine Prod.ext (map_smul (reverse (K := K)) _ _) ?_
        funext i
        change k • (p.2 i).val + a (k • p.1.val) i = k • ((p.2 i).val + a p.1.val i)
        simp only [a, Prod.smul_fst, map_smul, mul_smul_comm, smul_add] }
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro p q he
    have h := congrArg (fun z => reverse (K := K) z.val.1) he
    change reverse (K := K) (reverse (K := K) p.1.val) =
      reverse (K := K) (reverse (K := K) q.1.val) at h
    rw [reverse_twice, reverse_twice] at h
    refine Prod.ext (Subtype.ext h) (funext fun i => Subtype.ext ?_)
    have H := congrArg (fun z => z.val.2 i) he
    change (p.2 i).val + a p.1.val i = (q.2 i).val + a q.1.val i at H
    rw [h] at H
    exact add_right_cancel H
  · intro p
    have hy (i) : p.val.2 i - a p.val.1 i ∈ pairs L M g (d i) := by
      rw [← jump_zero, map_sub, p.property.2, sub_eq_zero]
      exact (hw i _).symm
    refine ⟨(⟨_, p.property.1⟩, fun i => ⟨_, hy i⟩), Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact reverse_twice _
    · funext i
      exact sub_add_cancel _ _

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
