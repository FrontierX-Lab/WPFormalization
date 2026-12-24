import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAlgebraDualBaseChange

/-! Linear maps into the genuine finite dual are the ground-linear
functionals of the original source module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry

variable (R B M : Type) [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]

local instance finiteDualHomAction : Module B (Module.Dual R B) := actualFiniteAlgebraDualModule

local instance finiteDualHomTower : IsScalarTower R B (Module.Dual R B) := by
  apply IsScalarTower.of_algebraMap_smul
  intro a l
  apply LinearMap.ext
  intro b
  rw [actualFiniteAlgebraDualModule_smul_apply]
  change l (algebraMap R B a * b) = a • l b
  rw [← Algebra.smul_def, map_smul]

/-- Evaluating the source-linear functional at the genuine unit
identifies Hom into the true finite dual with the original ground dual. -/
def actualFiniteAlgebraDualHomEquiv : (M →ₗ[B] Module.Dual R B) ≃ₗ[R] Module.Dual R M := by
  let eval : Module.Dual R B →ₗ[R] R :=
    { toFun := fun l => l 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lift (l : Module.Dual R M) (m : M) : Module.Dual R B :=
    { toFun := fun b => l (b • m)
      map_add' := by intro a b; rw [add_smul, map_add]
      map_smul' := by intro a b; rw [smul_assoc, map_smul]; rfl }
  refine
    { toFun := fun g => eval.comp (g.restrictScalars R)
      invFun := fun l =>
        { toFun := lift l
          map_add' := by
            intro a b
            apply LinearMap.ext
            intro t
            change l (t • (a + b)) = l (t • a) + l (t • b)
            rw [smul_add, map_add]
          map_smul' := by
            intro b m
            apply LinearMap.ext
            intro c
            change l (c • (b • m)) = (b • lift l m) c
            rw [actualFiniteAlgebraDualModule_smul_apply, smul_smul, mul_comm c b]
            rfl }
      left_inv := ?_
      right_inv := ?_
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  · intro g
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro b
    change g (b • m) 1 = g m b
    rw [map_smul, actualFiniteAlgebraDualModule_smul_apply, mul_one]
  · intro l
    apply LinearMap.ext
    intro m
    change l (1 • m) = l m
    rw [one_smul]

/-- The exact ground-linear functional reads the original value at one. -/
theorem actualFiniteAlgebraDualHomEquiv_apply (g : M →ₗ[B] Module.Dual R B) (m : M) :
    actualFiniteAlgebraDualHomEquiv R B M g m = g m 1 := rfl

/-- The inverse reads the genuine original source action before evaluation. -/
theorem actualFiniteAlgebraDualHomEquiv_symm_apply (l : Module.Dual R M) (m : M) (b : B) :
    (actualFiniteAlgebraDualHomEquiv R B M).symm l m b = l (b • m) := rfl

end WP.AlgebraicGeometry
