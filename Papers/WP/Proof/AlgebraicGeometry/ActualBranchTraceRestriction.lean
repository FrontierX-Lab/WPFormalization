import Papers.WP.Proof.AlgebraicGeometry.ActualPencilWeightedTraceDimension

/-! A bound on the normalization quotient using trace functionals on a special fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    (i : B →ₐ[R] C)

def restriction : C →ₗ[R] Dual R B :=
  i.toLinearMap.dualMap.comp (Algebra.traceForm R C)

theorem restriction_apply (c : C) (b : B) :
    restriction i c b = Algebra.trace R C (c * i b) := rfl

variable [IsDomain R] [Free R B] [Module.Finite R B] [Free R C] [Module.Finite R C]
    (hi : Injective i) {d : R} (hd : d ≠ 0) (hs : ∀ c, d • c ∈ i.toLinearMap.range)

include hi hd hs in
theorem trace_eq (b : B) : Algebra.trace R C (i b) = Algebra.trace R B b := by
  let e := LinearEquiv.ofInjective i.toLinearMap hi
  let a := e.symm.toLinearMap.comp
    ((d • (LinearMap.id : C →ₗ[R] C)).codRestrict i.toLinearMap.range hs)
  have ha (c : C) : i (a c) = d • c :=
    LinearEquiv.ofInjective_symm_apply i.toLinearMap (h := hi) ⟨d • c,hs c⟩
  let t := a.comp (Algebra.lmul R C (i b))
  have h₁ : t.comp i.toLinearMap = d • Algebra.lmul R B b := by
    ext x
    apply hi
    change i (a (i b * i x)) = i (d • (b * x))
    rw [ha, map_smul, map_mul]
  have h₂ : i.toLinearMap.comp t = d • Algebra.lmul R C (i b) := by
    ext c
    exact ha (i b * c)
  have h := LinearMap.trace_comp_comm' i.toLinearMap t
  rw [h₁, h₂, map_smul, map_smul] at h
  exact (smul_right_injective R hd h).symm

include hi hd hs in
theorem restriction_comp (b : B) :
    restriction i (i b) = Algebra.traceForm R B b := by
  ext x
  rw [restriction_apply, ← map_mul, trace_eq i hi hd hs]
  rfl

include hi hd hs in
theorem restriction_injective (h : Injective (Algebra.traceForm R B)) :
    Injective (restriction i) := by
  intro x y e
  obtain ⟨u,hu⟩ := hs x
  obtain ⟨v,hv⟩ := hs y
  change i u = d • x at hu
  change i v = d • y at hv
  have he : u = v := by
    apply h
    rw [← restriction_comp i hi hd hs, ← restriction_comp i hi hd hs,
      hu, hv, map_smul, map_smul, e]
  apply smul_right_injective C hd
  exact hu.symm.trans ((congrArg i he).trans hv)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
