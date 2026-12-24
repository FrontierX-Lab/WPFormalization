import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.Maps

/-! Effective affine algebra descent in the coaction presentation, with the
original algebra recovered by the extension of its invariant subalgebra. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
variable (A : Type*) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- The counit of extension and restriction of scalars for algebras. -/
def baseChangeFold : S ⊗[R] A →ₐ[S] A := (AlgHom.id R A).liftEquiv R S A A

@[simp]
theorem baseChangeFold_tmul (s : S) (a : A) :
    baseChangeFold R S A (s ⊗ₜ[R] a) = s • a := rfl

private abbrev extendAlgMap {C D : Type*} [CommRing C] [CommRing D]
    [Algebra R C] [Algebra R D] (g : C →ₐ[R] D) :=
  Algebra.TensorProduct.map (AlgHom.id S S) g

private theorem baseChangeFold_naturality {A B : Type*}
    [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (g : A →ₐ[S] B) : (baseChangeFold R S B).comp (extendAlgMap R S (g.restrictScalars R)) =
      g.comp (baseChangeFold R S A) := by
  apply (AlgHom.liftEquiv R S A B).symm.injective
  ext a
  simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, extendAlgMap,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.restrictScalars_apply,
    baseChangeFold_tmul, one_smul]

omit [Algebra S A] [IsScalarTower R S A] in
private theorem baseChangeFold_insert :
    (baseChangeFold R S (S ⊗[R] A)).comp
        (extendAlgMap R S (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)) =
      AlgHom.id S (S ⊗[R] A) := by
  apply (AlgHom.liftEquiv R S A (S ⊗[R] A)).symm.injective
  ext a
  simp only [AlgHom.liftEquiv_symm_apply, AlgHom.comp_apply, extendAlgMap,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, baseChangeFold_tmul, one_smul,
    Algebra.TensorProduct.includeRight_apply]

/-- The given morphism and two coalgebra equations on the actual
successive tensor extensions of the original algebra. -/
structure AffineAlgebraDescentDatum where
  coaction : A →ₐ[S] S ⊗[R] A
  counit : (baseChangeFold R S A).comp coaction = AlgHom.id S A
  cocycle : (extendAlgMap R S (coaction.restrictScalars R)).comp coaction =
    (extendAlgMap R S (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)).comp coaction

namespace AffineAlgebraDescentDatum

variable {R S A} (D : AffineAlgebraDescentDatum R S A)

/-- The invariant `R`-subalgebra of the given `S`-algebra. -/
def invariant : Subalgebra R A :=
  AlgHom.equalizer (D.coaction.restrictScalars R) Algebra.TensorProduct.includeRight

private abbrev extendedEqualizer : Subalgebra S (S ⊗[R] A) :=
  AlgHom.equalizer (extendAlgMap R S (D.coaction.restrictScalars R))
    (extendAlgMap R S (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A))

private def coactionIntoEqualizer : A →ₐ[S] D.extendedEqualizer :=
  D.coaction.codRestrict _ (fun a => AlgHom.congr_fun D.cocycle a)

private theorem fold_mem_inverse (z : D.extendedEqualizer) :
    D.coaction (baseChangeFold R S A z.val) = z.val := by
  have h := congrArg (baseChangeFold R S (S ⊗[R] A)) z.property
  change ((baseChangeFold R S (S ⊗[R] A)).comp
      (extendAlgMap R S (D.coaction.restrictScalars R))) z.val =
    ((baseChangeFold R S (S ⊗[R] A)).comp
      (extendAlgMap R S (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A))) z.val at h
  rw [baseChangeFold_naturality R S D.coaction, baseChangeFold_insert R S A] at h
  exact h

private def extendedEqualizerEquiv : D.extendedEqualizer ≃ₐ[S] A :=
  AlgEquiv.ofAlgHom ((baseChangeFold R S A).comp D.extendedEqualizer.val) D.coactionIntoEqualizer
    (by ext a; exact AlgHom.congr_fun D.counit a)
    (by ext z; exact D.fold_mem_inverse z)

/-- Extending scalars in the actual invariant algebra recovers the given
algebra with its original map into the twofold scalar extension. -/
def effective [Module.Flat R S] : S ⊗[R] D.invariant ≃ₐ[S] A :=
  (AlgHom.tensorEqualizerEquiv S S (D.coaction.restrictScalars R)
    Algebra.TensorProduct.includeRight).trans D.extendedEqualizerEquiv

/-- The recovery map is the original scalar action on invariant elements. -/
@[simp]
theorem effective_tmul [Module.Flat R S] (s : S) (a : D.invariant) :
    D.effective (s ⊗ₜ[R] a) = s • (a : A) := rfl

/-- The recovered algebra realizes the original coaction as the
extension of the inclusion of the invariant algebra. -/
theorem effective_coaction [Module.Flat R S] (z : S ⊗[R] D.invariant) :
    D.coaction (D.effective z) = extendAlgMap R S D.invariant.val z := by
  let e := AlgHom.tensorEqualizerEquiv S S (D.coaction.restrictScalars R)
    (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)
  change D.coaction (baseChangeFold R S A (e z).val) = _
  rw [D.fold_mem_inverse (e z)]
  exact AlgHom.coe_tensorEqualizer S S (D.coaction.restrictScalars R)
    Algebra.TensorProduct.includeRight z

end AffineAlgebraDescentDatum

namespace AffineCech

open Algebra.TensorProduct

variable {R S A}

/-- Exchange the first two scalar factors of the actual triple tensor algebra. -/
def exchangeFirstTwo : S ⊗[R] (S ⊗[R] A) ≃ₐ[R] S ⊗[R] (S ⊗[R] A) :=
  let a := Algebra.TensorProduct.assoc R R R S S A
  a.symm.trans ((Algebra.TensorProduct.congr (Algebra.TensorProduct.comm R S S)
    (AlgEquiv.refl : A ≃ₐ[R] A)).trans a)

omit [Algebra S A] [IsScalarTower R S A] in
@[simp]
theorem exchangeFirstTwo_tmul (s t : S) (a : A) :
    exchangeFirstTwo (s ⊗ₜ[R] (t ⊗ₜ[R] a)) = t ⊗ₜ[R] (s ⊗ₜ[R] a) := by
  unfold exchangeFirstTwo
  rw [AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_symm_tmul, AlgEquiv.trans_apply]
  change Algebra.TensorProduct.assoc R R R S S A
    (Algebra.TensorProduct.map (Algebra.TensorProduct.comm R S S).toAlgHom (AlgHom.id R A)
      ((s ⊗ₜ[R] t) ⊗ₜ[R] a)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.comm_tmul,
    AlgHom.id_apply, Algebra.TensorProduct.assoc_tmul]

omit [Algebra S A] [IsScalarTower R S A] in
@[simp]
private theorem exchangeFirstTwo_twice (z : S ⊗[R] (S ⊗[R] A)) :
    exchangeFirstTwo (exchangeFirstTwo z) = z := by
  induction z with
  | add x y hx hy => simp [hx, hy]
  | tmul s x =>
    induction x with
    | add x y hx hy => simp [tmul_add, hx, hy]
    | tmul t a => simp

omit [Algebra S A] [IsScalarTower R S A] in
private theorem exchangeFirstTwo_insert (z : S ⊗[R] A) :
    exchangeFirstTwo (1 ⊗ₜ[R] z) =
      extendAlgMap R S (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) z := by
  induction z with
  | add x y hx hy => simp [tmul_add, hx, hy]
  | tmul s a =>
    simp only [exchangeFirstTwo_tmul, extendAlgMap, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, includeRight_apply]

omit [Algebra S A] [IsScalarTower R S A] in
private theorem extend_transition_on_insert (θ : S ⊗[R] A ≃ₐ[R] S ⊗[R] A)
    (z : S ⊗[R] A) :
    extendAlgMap R S θ.toAlgHom (exchangeFirstTwo (1 ⊗ₜ[R] z)) =
      extendAlgMap R S (θ.toAlgHom.comp Algebra.TensorProduct.includeRight) z := by
  induction z with
  | add x y hx hy => simp [tmul_add, hx, hy]
  | tmul s a => simp only [exchangeFirstTwo_tmul, extendAlgMap, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgHom.comp_apply, includeRight_apply]

/-- A normalized affine Čech datum written after identifying both actual
scalar extensions with the same tensor algebra and exchanging the two base legs. -/
structure Datum where
  transition : S ⊗[R] A ≃ₐ[R] S ⊗[R] A
  sourceScalar (s : S) : transition (s ⊗ₜ[R] 1) = 1 ⊗ₜ[R] algebraMap S A s
  targetScalar (s : S) : transition (1 ⊗ₜ[R] algebraMap S A s) = s ⊗ₜ[R] 1
  diagonal (z : S ⊗[R] A) : baseChangeFold R S A (transition z) = baseChangeFold R S A z
  triple (z : S ⊗[R] (S ⊗[R] A)) :
    let L := extendAlgMap R S transition.toAlgHom
    exchangeFirstTwo (L (exchangeFirstTwo (L z))) = L (exchangeFirstTwo z)

private def normalizedCoaction (θ : S ⊗[R] A ≃ₐ[R] S ⊗[R] A)
    (h : ∀ s : S, θ (1 ⊗ₜ[R] algebraMap S A s) = s ⊗ₜ[R] 1) : A →ₐ[S] S ⊗[R] A where
  __ := (θ.toAlgHom.comp Algebra.TensorProduct.includeRight).toRingHom
  commutes' s := h s

private theorem normalizedCoaction_cocycle (θ : S ⊗[R] A ≃ₐ[R] S ⊗[R] A)
    (h : ∀ s : S, θ (1 ⊗ₜ[R] algebraMap S A s) = s ⊗ₜ[R] 1)
    (hTriple : ∀ z : S ⊗[R] (S ⊗[R] A),
      let L := extendAlgMap R S θ.toAlgHom
      exchangeFirstTwo (L (exchangeFirstTwo (L z))) = L (exchangeFirstTwo z)) :
    (extendAlgMap R S ((normalizedCoaction θ h).restrictScalars R)).comp (normalizedCoaction θ h) =
      (extendAlgMap R S (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)).comp
        (normalizedCoaction θ h) := by
  ext a
  let L := extendAlgMap R S θ.toAlgHom
  let z : S ⊗[R] (S ⊗[R] A) := 1 ⊗ₜ[R] (1 ⊗ₜ[R] a)
  let v := θ (1 ⊗ₜ[R] a)
  have hZ : exchangeFirstTwo z = z := exchangeFirstTwo_tmul 1 1 a
  have hL : L z = 1 ⊗ₜ[R] v := rfl
  have h := hTriple z
  change exchangeFirstTwo (L (exchangeFirstTwo (L z))) = L (exchangeFirstTwo z) at h
  rw [hZ, hL] at h
  have h' := congrArg (exchangeFirstTwo (R := R) (S := S) (A := A)) h
  rw [exchangeFirstTwo_twice, extend_transition_on_insert θ v, exchangeFirstTwo_insert v] at h'
  exact h'

/-- The normalized affine cocycle specializes to the original diagonal.
The invertible pair comparison makes its normalized coaction injective. -/
theorem diagonal_of_normalizedTriple (θ : S ⊗[R] A ≃ₐ[R] S ⊗[R] A)
    (hSource : ∀ s : S, θ (s ⊗ₜ[R] 1) = 1 ⊗ₜ[R] algebraMap S A s)
    (hTarget : ∀ s : S, θ (1 ⊗ₜ[R] algebraMap S A s) = s ⊗ₜ[R] 1)
    (hTriple : ∀ z : S ⊗[R] (S ⊗[R] A),
      let L := extendAlgMap R S θ.toAlgHom
      exchangeFirstTwo (L (exchangeFirstTwo (L z))) = L (exchangeFirstTwo z))
    (z : S ⊗[R] A) : baseChangeFold R S A (θ z) = baseChangeFold R S A z := by
  let c := normalizedCoaction θ hTarget
  have hInjective : Function.Injective c := by
    intro a b hab
    have he : θ ((1 : S) ⊗ₜ[R] a) = θ (1 ⊗ₜ[R] b) := hab
    simpa only [baseChangeFold_tmul, one_smul] using
      congrArg (baseChangeFold R S A) (θ.injective he)
  have hCounit (a : A) : baseChangeFold R S A (θ ((1 : S) ⊗ₜ[R] a)) = a := by
    let v := c a
    have h := AlgHom.congr_fun (normalizedCoaction_cocycle θ hTarget hTriple) a
    have hFold := congrArg (baseChangeFold R S (S ⊗[R] A)) h
    change ((baseChangeFold R S (S ⊗[R] A)).comp (extendAlgMap R S (c.restrictScalars R))) v =
      ((baseChangeFold R S (S ⊗[R] A)).comp
        (extendAlgMap R S (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A))) v at hFold
    rw [baseChangeFold_naturality R S c, baseChangeFold_insert R S A] at hFold
    exact hInjective hFold
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    have h : (s ⊗ₜ[R] a) = (s ⊗ₜ[R] (1 : A)) * (1 ⊗ₜ[R] a) := by
      rw [tmul_mul_tmul, mul_one, one_mul]
    conv_lhs => rw [h, map_mul, hSource, map_mul]
    rw [baseChangeFold_tmul, one_smul, hCounit, baseChangeFold_tmul, Algebra.smul_def]

variable (D : Datum (R := R) (S := S) (A := A))

private def coactionOfDatum : A →ₐ[S] S ⊗[R] A := normalizedCoaction D.transition D.targetScalar

@[simp]
private theorem coactionOfDatum_apply (a : A) :
    coactionOfDatum D a = D.transition (1 ⊗ₜ[R] a) := rfl

/-- The original affine pair transformation defines a descent coaction.
The triple equation is evaluated on the two unit scalar legs. -/
def Datum.toDescent : AffineAlgebraDescentDatum R S A where
  coaction := coactionOfDatum D
  counit := by
    ext a
    change baseChangeFold R S A (D.transition (1 ⊗ₜ[R] a)) = a
    exact (D.diagonal _).trans (one_smul S a)
  cocycle := normalizedCoaction_cocycle D.transition D.targetScalar D.triple

/-- The algebra of the original affine chart is recovered from the actual
invariants, and the comparison recovers the original pair transition on
all products of a scalar and a descended element. -/
theorem Datum.effective_transition [Module.Flat R S] (s : S)
    (z : S ⊗[R] D.toDescent.invariant) :
    D.transition (s ⊗ₜ[R] (D.toDescent.effective z)) =
      (1 ⊗ₜ[R] algebraMap S A s) * extendAlgMap R S D.toDescent.invariant.val z := by
  have h := D.toDescent.effective_coaction z
  change D.transition (1 ⊗ₜ[R] (D.toDescent.effective z)) = _ at h
  calc
    _ = D.transition ((s ⊗ₜ[R] (1 : A)) * (1 ⊗ₜ[R] D.toDescent.effective z)) := by
      rw [tmul_mul_tmul, mul_one, one_mul]
    _ = _ := by rw [map_mul, D.sourceScalar, h]

/-- Extending the recovery isomorphism to the common tensor algebra
used to present the two original affine overlaps. -/
def Datum.extendedRecovery [Module.Flat R S] :
    S ⊗[R] (S ⊗[R] D.toDescent.invariant) ≃ₐ[R] S ⊗[R] A :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[R] S)
    (D.toDescent.effective.restrictScalars R)

@[simp]
theorem Datum.extendedRecovery_tmul [Module.Flat R S] (s : S)
    (z : S ⊗[R] D.toDescent.invariant) :
    D.extendedRecovery (s ⊗ₜ[R] z) = s ⊗ₜ[R] D.toDescent.effective z := rfl

/-- In the actual normalized overlap, the original Čech transformation
is exactly the scalar exchange of the descended algebra. -/
theorem Datum.extendedRecovery_commutes [Module.Flat R S]
    (z : S ⊗[R] (S ⊗[R] D.toDescent.invariant)) :
    D.transition (D.extendedRecovery z) = D.extendedRecovery (exchangeFirstTwo z) := by
  induction z with
  | add x y hx hy => simp [hx, hy]
  | tmul s z =>
    rw [D.extendedRecovery_tmul, D.effective_transition]
    induction z with
    | add x y hx hy => simp [tmul_add, mul_add, hx, hy]
    | tmul t a =>
      rw [exchangeFirstTwo_tmul, D.extendedRecovery_tmul, D.toDescent.effective_tmul]
      change (1 ⊗ₜ[R] algebraMap S A s) *
          (extendAlgMap R S D.toDescent.invariant.val) (t ⊗ₜ[R] a) = t ⊗ₜ[R] (s • (a : A))
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Subalgebra.val_apply,
        tmul_mul_tmul, one_mul, Algebra.smul_def]

end AffineCech

end WP.AlgebraicGeometry.AffineDescent
