import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAlgebraDualCoefficientEquiv

/-! The genuine finite dual and its original source action transport
through simultaneous coefficient and source ring identifications. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S B T : Type} [CommRing R] [CommRing S] [CommRing B] [CommRing T]
  [Algebra R B] [Algebra S T]
  (eR : R ≃+* S) (eB : B ≃+* T)
  (h : ∀ r, eB (algebraMap R B r) = algebraMap S T (eR r))

local instance finiteDualOriginalInvPair : RingHomInvPair eB.toRingHom eB.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv eB

local instance finiteDualNewInvPair : RingHomInvPair eB.symm.toRingHom eB.toRingHom :=
  RingHomInvPair.of_ringEquiv eB.symm

local instance finiteDualRingEquivOriginalModule : Module B (Module.Dual R B) :=
  actualFiniteAlgebraDualModule

local instance finiteDualRingEquivNewModule : Module T (Module.Dual S T) :=
  actualFiniteAlgebraDualModule

private def changeDual (f : Module.Dual R B) : Module.Dual S T where
  toFun t := eR (f (eB.symm t))
  map_add' t u := by simp only [map_add]
  map_smul' s t := by
    have hh := h (eR.symm s)
    rw [eR.apply_symm_apply] at hh
    change eR (f (eB.symm (s • t))) = s * eR (f (eB.symm t))
    rw [Algebra.smul_def, ← hh, map_mul eB.symm, RingEquiv.symm_apply_apply,
      ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply]

private theorem changeDual_apply (f : Module.Dual R B) (t : T) :
    changeDual eR eB h f t = eR (f (eB.symm t)) := rfl

include h in
private theorem groundInverse :
    ∀ s, eB.symm (algebraMap S T s) = algebraMap R B (eR.symm s) := by
  intro s
  apply eB.injective
  rw [eB.apply_symm_apply, h, eR.apply_symm_apply]

/-- The actual finite dual transports semilinearly over the genuine
isomorphism of original source rings. -/
def actualFiniteAlgebraDualRingEquiv :
    Module.Dual R B ≃ₛₗ[eB.toRingHom] Module.Dual S T where
  toFun := changeDual eR eB h
  invFun := changeDual eR.symm eB.symm (groundInverse eR eB h)
  left_inv f := by
    apply LinearMap.ext
    intro x
    rw [changeDual_apply, changeDual_apply, RingEquiv.symm_symm,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  right_inv f := by
    apply LinearMap.ext
    intro x
    rw [changeDual_apply, changeDual_apply, RingEquiv.symm_symm,
      RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  map_add' f g := by
    apply LinearMap.ext
    intro x
    simp only [changeDual_apply, LinearMap.add_apply, map_add]
  map_smul' b f := by
    apply LinearMap.ext
    intro x
    change changeDual eR eB h (b • f) x = (eB b • changeDual eR eB h f) x
    rw [changeDual_apply, actualFiniteAlgebraDualModule_smul_apply,
      actualFiniteAlgebraDualModule_smul_apply, changeDual_apply,
      map_mul eB.symm, RingEquiv.symm_apply_apply]

/-- Exact actual finite-dual evaluation through both identified rings. -/
theorem actualFiniteAlgebraDualRingEquiv_apply (f : Module.Dual R B) (t : T) :
    actualFiniteAlgebraDualRingEquiv eR eB h f t = eR (f (eB.symm t)) := rfl

/-- The genuine trace transports with both original ring identifications. -/
theorem actualFiniteAlgebraDualRingEquiv_trace :
    actualFiniteAlgebraDualRingEquiv eR eB h (Algebra.trace R B) = Algebra.trace S T := by
  apply LinearMap.ext
  intro t
  change eR (Algebra.trace R B (eB.symm t)) = Algebra.trace S T t
  have he := Algebra.trace_eq_of_equiv_equiv eR eB (RingHom.ext fun r => (h r).symm) (eB.symm t)
  exact (congrArg eR he).trans (by simp)

variable (W : Type) [CommRing W] [Algebra B W] [Algebra T W]
  (k : ∀ b, algebraMap B W b = algebraMap T W (eB b))

private def carrierSemilinear (k : ∀ b, algebraMap B W b = algebraMap T W (eB b)) :
    W ≃ₛₗ[eB.toRingHom] W :=
  { AddEquiv.refl W with
    map_smul' := fun b x => by
      change b • x = eB b • x
      rw [Algebra.smul_def, Algebra.smul_def, k] }

private abbrev pullbackCongr :=
  TensorProduct.congr (carrierSemilinear eB W k) (actualFiniteAlgebraDualRingEquiv eR eB h)

/-- The actual finite-dual pullbacks agree on the genuine common
source ring where the two original source actions are identified. -/
def actualFiniteAlgebraDualRingEquivPullback :
    W ⊗[B] Module.Dual R B ≃ₗ[W] W ⊗[T] Module.Dual S T :=
  { (pullbackCongr eR eB h W k).toAddEquiv with
    map_smul' := by
      intro w x
      change pullbackCongr eR eB h W k (w • x) = w • pullbackCongr eR eB h W k x
      induction x using TensorProduct.inductionOn with
      | tmul a f =>
        rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.congr_tmul,
          TensorProduct.congr_tmul, TensorProduct.smul_tmul', smul_eq_mul]
        rfl
      | add x y hx hy => simp only [smul_add, map_add, hx, hy] }

/-- The source scalar tensor is literal under actual finite-dual pullback. -/
theorem actualFiniteAlgebraDualRingEquivPullback_tmul (a : W) (f : Module.Dual R B) :
    actualFiniteAlgebraDualRingEquivPullback eR eB h W k (a ⊗ₜ[B] f) =
      a ⊗ₜ[T] actualFiniteAlgebraDualRingEquiv eR eB h f := rfl

/-- The original trace pulls back to the same actual trace section. -/
theorem actualFiniteAlgebraDualRingEquivPullback_trace :
    actualFiniteAlgebraDualRingEquivPullback eR eB h W k ((1 : W) ⊗ₜ[B] Algebra.trace R B) =
      (1 : W) ⊗ₜ[T] Algebra.trace S T := by
  rw [actualFiniteAlgebraDualRingEquivPullback_tmul, actualFiniteAlgebraDualRingEquiv_trace]

end WP.AlgebraicGeometry
