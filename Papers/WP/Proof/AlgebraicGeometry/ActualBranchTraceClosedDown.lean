import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceReducedFree
/-! Going down after restriction to the closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B]

theorem closed_going_down [Algebra.HasGoingDown R B] (hs : Surjective (algebraMap R S)) :
    Algebra.HasGoingDown S (S ⊗[R] B) := by
  let i := Algebra.TensorProduct.includeRight (R := R) (A := S) (B := B)
  have hi : Surjective i := Algebra.TensorProduct.includeRight_surjective B hs
  have eq (r : R) : i (algebraMap R B r) =
      algebraMap S (S ⊗[R] B) (algebraMap R S r) := by
    rw [i.commutes,← IsScalarTower.algebraMap_apply]
  constructor
  intro p hp Q hQ hlt
  let D := Q.comap i
  let _ : D.IsPrime := Ideal.comap_isPrime i Q
  have hle : p.under R ≤ D.under R := by
    intro r hr
    change i (algebraMap R B r) ∈ Q
    rw [eq]
    exact hlt.le hr
  obtain ⟨P,hP,hp',ho⟩ := Ideal.exists_ideal_le_liesOver_of_le D hle
  let g := Ideal.Quotient.mkₐ R P
  let j := Algebra.ofId R S
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := j) hs
  have hk (x) (hx : x ∈ RingHom.ker j) : Algebra.ofId R (B ⧸ P) x = 0 := by
    change algebraMap R (B ⧸ P) x = 0
    rw [← g.commutes]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change x ∈ P.under R
    rw [← P.over_def (p.under R)]
    change j x ∈ p
    rw [RingHom.mem_ker.mp hx]
    exact p.zero_mem
  let u := (Ideal.Quotient.liftₐ _ _ hk).comp e.symm.toAlgHom
  let w := Algebra.TensorProduct.lift (R := R) (S := R) u g (fun _ _ => Commute.all _ _)
  let J := Ideal.comap w (⊥ : Ideal (B ⧸ P))
  have hm (x : B) : i x ∈ J ↔ x ∈ P := by
    change w (1 ⊗ₜ[R] x) = 0 ↔ _
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨J,?_,Ideal.comap_isPrime w _,⟨?_⟩⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := hi z
    exact hP ((hm _).mp hz)
  · apply Ideal.comap_injective_of_surjective _ hs
    change p.under R = _
    rw [P.over_def (p.under R)]
    ext r
    change algebraMap R B r ∈ P ↔ algebraMap S (S ⊗[R] B) (algebraMap R S r) ∈ J
    rw [← eq, hm]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
