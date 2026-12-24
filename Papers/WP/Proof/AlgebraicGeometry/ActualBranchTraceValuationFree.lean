import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLiftBasis
/-! Free bases lifting across a valuation fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B]

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra V R]
    (hf : ∀ r : R, ∃ (d : V) (u : R), algebraMap R S u ≠ 0 ∧ algebraMap V R d * u = r)
    (hB : ∀ d : V, d ≠ 0 → ∀ b : B, algebraMap V R d • b = 0 → b = 0)

include hf hB in
theorem free_of_fibre [IsLocalRing R] [Nontrivial S] [Module.Finite R B]
    (hs : Surjective (algebraMap R S)) [Free S (S ⊗[R] B)] :
    Free R B := by
  classical
  let b := Free.chooseBasis S (S ⊗[R] B)
  let ι := Free.ChooseBasisIndex S (S ⊗[R] B)
  let e := b.equivFun.symm.restrictScalars R
  let r : (ι → R) →ₗ[R] (ι → S) :=
    LinearMap.pi fun i => (Algebra.linearMap R S).comp (LinearMap.proj i)
  let u := TensorProduct.mk R S B 1
  have hu : Surjective u := Algebra.TensorProduct.includeRight_surjective B hs
  obtain ⟨g,hg⟩ := Module.projective_lifting_property u (e.toLinearMap.comp r) hu
  have h (z : ι → R) : u (g z) = e (r z) := DFunLike.congr_fun hg z
  have hsur : Surjective g := by
    apply lift_surjective hs
    intro x
    choose z hz using fun i => hs (e.symm x i)
    exact ⟨z,(h z).trans ((congrArg e (show r z = e.symm x from funext hz)).trans
      (e.apply_symm_apply x))⟩
  have hinj : Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    ext i
    by_contra hn
    obtain ⟨d,w,hd,⟨j,hj⟩,hw⟩ := primitive_column hf z i hn
    have he : algebraMap V R d • w = z := funext hw
    have hzero : g w = 0 := hB d hd (g w) (by rw [← map_smul,he,hz])
    have h₀ := h w
    rw [hzero,map_zero] at h₀
    have hh : r w = 0 := e.injective (h₀.symm.trans (map_zero e).symm)
    exact hj (congrFun hh j)
  exact Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨hinj,hsur⟩)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
