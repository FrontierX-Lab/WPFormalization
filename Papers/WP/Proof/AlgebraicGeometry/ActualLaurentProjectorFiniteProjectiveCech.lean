import Papers.WP.Proof.AlgebraicGeometry.ActualInvariantLaurentCechTail
import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentFiniteProjectiveCechModel

/-! Projectors on polynomial lattices preserve the genuine Laurent tails.
The original projected two-open difference has a finite projective model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Finsupp

namespace WP.AlgebraicGeometry

variable {R J : Type} [CommRing R]

private abbrev L := J × ℤ →₀ R
private abbrev U (J : Type) : Set (J × ℤ) := {i | 0 ≤ i.2}
private abbrev V (J : Type) : Set (J × ℤ) := {i | i.2 ≤ 0}
private abbrev N (J : Type) (D : ℕ) : Set (J × ℤ) := {i | i.2 < -(D : ℤ)}
private abbrev S (D : Set (J × ℤ)) := Finsupp.supported R R D

/-- An operator on Laurent coefficients commutes with monomial translations. -/
def ActualLaurentCoefficientShift (P : L (R := R) (J := J) →ₗ[R] L (R := R) (J := J)) : Prop :=
  ∀ a b m k, P (single (a, m) (1 : R)) (b, k) =
    P (single (a, 0) (1 : R)) (b, k - m)

variable (P : L (R := R) (J := J) →ₗ[R] L (R := R) (J := J))

/-- A Laurent operator preserving the negative polynomial lattice preserves
every actual translated negative tail. -/
theorem actualLaurentCoefficient_mapsTo_negativeTail
    (hShift : ActualLaurentCoefficientShift P)
    (hV : ∀ x ∈ S (R := R) (V J), P x ∈ S (R := R) (V J)) (D : ℕ) :
    ∀ x ∈ S (R := R) (N J D), P x ∈ S (R := R) (N J D) := by
  intro x hx
  change x ∈ Finsupp.supported R R (N J D) at hx
  change P x ∈ Finsupp.supported R R (N J D)
  rw [Finsupp.supported_eq_span_single] at hx
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
    rw [map_add]
    exact Submodule.add_mem _ hx hy) (fun r x _ hx => by
      rw [map_smul]
      exact Submodule.smul_mem _ r hx) hx
  rintro _ ⟨a, ha, rfl⟩
  refine (Finsupp.mem_supported' R _).mpr ?_
  intro b hb
  rw [show P (single a (1 : R)) b =
      P (single (a.1, 0) (1 : R)) (b.1, b.2 - a.2) from
    hShift a.1 b.1 a.2 b.2]
  have h := hV (single (a.1, 0) 1) (Finsupp.single_mem_supported R 1 (le_refl (0 : ℤ)))
  apply (Finsupp.mem_supported' R _).mp h
  change ¬ b.2 - a.2 ≤ 0
  change a.2 < -(D : ℤ) at ha
  change ¬ b.2 < -(D : ℤ) at hb
  omega

variable (Q : L (R := R) (J := J) →ₗ[R] L (R := R) (J := J))

private abbrev sourceProjector
    (hU : ∀ x ∈ S (R := R) (U J), P x ∈ S (R := R) (U J))
    (hV : ∀ x ∈ S (R := R) (V J), Q x ∈ S (R := R) (V J)) :=
  (P.restrict hU).prodMap (Q.restrict hV)

variable (e : L (R := R) (J := J) ≃ₗ[R] L (R := R) (J := J))

private theorem sourceProjector_comm
    (hU : ∀ x ∈ S (R := R) (U J), P x ∈ S (R := R) (U J))
    (hV : ∀ x ∈ S (R := R) (V J), Q x ∈ S (R := R) (V J))
    (hComm : P.comp e.toLinearMap = e.toLinearMap.comp Q) :
    (actualTwoOpenSupportedDifference (U J) (V J) e).comp (sourceProjector P Q hU hV) =
      P.comp (actualTwoOpenSupportedDifference (U J) (V J) e) := by
  apply LinearMap.ext
  intro x
  change -P x.1.val + e (Q x.2.val) = P (-x.1.val + e x.2.val)
  rw [map_add, map_neg]
  exact congrArg (-P x.1.val + ·) (LinearMap.congr_fun hComm x.2.val).symm

/-- The actual two-open Čech difference on polynomial projector images,
using the given Laurent overlap equivalence. -/
def actualLaurentProjectiveTwoOpenDifference
    (hU : ∀ x ∈ S (R := R) (U J), P x ∈ S (R := R) (U J))
    (hV : ∀ x ∈ S (R := R) (V J), Q x ∈ S (R := R) (V J))
    (hComm : P.comp e.toLinearMap = e.toLinearMap.comp Q) :
    (sourceProjector P Q hU hV).range →ₗ[R] P.range :=
  actualInvariantCechRangeMap _ _ _ (sourceProjector_comm P Q e hU hV hComm)

private abbrev conjugate {C D : Type} [AddCommGroup C] [AddCommGroup D]
    [Module R C] [Module R D] (e : C ≃ₗ[R] D) (P : C →ₗ[R] C) :=
  e.toLinearMap.comp (P.comp e.symm.toLinearMap)

private theorem conjugate_comm {C D : Type} [AddCommGroup C] [AddCommGroup D]
    [Module R C] [Module R D] (e : C ≃ₗ[R] D) (P : C →ₗ[R] C) :
    e.toLinearMap.comp P = (conjugate e P).comp e.toLinearMap := by
  apply LinearMap.ext
  intro x
  change e (P x) = e (P (e.symm (e x)))
  rw [e.symm_apply_apply]

private theorem conjugate_sq {C D : Type} [AddCommGroup C] [AddCommGroup D]
    [Module R C] [Module R D] (e : C ≃ₗ[R] D) (P : C →ₗ[R] C) (hP : P.comp P = P) :
    (conjugate e P).comp (conjugate e P) = conjugate e P := by
  apply LinearMap.ext
  intro x
  change e (P (e.symm (e (P (e.symm x))))) = e (P (e.symm x))
  rw [e.symm_apply_apply]
  exact congrArg e (LinearMap.congr_fun hP (e.symm x))

/-- Laurent-linear idempotents with actual positive and negative polynomial
lattices have a finite projective model on their original Čech difference.
The other summand is the identity on the same actual tail image. -/
theorem actualLaurentProjectiveTwoOpenDifference_finiteProjectiveModel [Finite J]
    (hU : ∀ x ∈ S (R := R) (U J), P x ∈ S (R := R) (U J))
    (hV : ∀ x ∈ S (R := R) (V J), Q x ∈ S (R := R) (V J))
    (hComm : P.comp e.toLinearMap = e.toLinearMap.comp Q)
    (hE : ActualLaurentTransitionShifts e) (hQshift : ActualLaurentCoefficientShift Q)
    (hP : P.comp P = P) (hQ : Q.comp Q = Q) :
    ∃ (T A B : Type) (_ : AddCommGroup T) (_ : AddCommGroup A) (_ : AddCommGroup B)
      (_ : Module R T) (_ : Module R A) (_ : Module R B),
      Module.Finite R A ∧ Module.Projective R A ∧ Module.Finite R B ∧ Module.Projective R B ∧
      ∃ (d : A →ₗ[R] B) (e₀ : (sourceProjector P Q hU hV).range ≃ₗ[R] T × A)
        (e₁ : P.range ≃ₗ[R] T × B), ∀ x,
        e₁ (actualLaurentProjectiveTwoOpenDifference P Q e hU hV hComm x) =
          (LinearMap.id.prodMap d) (e₀ x) := by
  obtain ⟨D, hN, A, B, hA, hAp, hB, hBp, d, e₀, e₁, h, h₀, h₁⟩ :=
    actualLaurentTwoOpenDifference_finiteProjectiveModel_preservesTail e hE
  let U₀ := P.restrict hU
  let V₀ := Q.restrict hV
  let N₀ := Q.restrict (actualLaurentCoefficient_mapsTo_negativeTail Q hQshift hV D)
  let H := U₀.prodMap N₀
  let C := U₀.prodMap V₀
  let EA := conjugate e₀ C
  let EB := conjugate e₁ P
  have hHH : H.comp H = H := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (Subtype.ext (LinearMap.congr_fun hP x.1.val))
      (Subtype.ext (LinearMap.congr_fun hQ x.2.val))
  have hCC : C.comp C = C := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (Subtype.ext (LinearMap.congr_fun hP x.1.val))
      (Subtype.ext (LinearMap.congr_fun hQ x.2.val))
  have hEA : ∀ t, EA (t, 0) = (H t, 0) := by
    intro t
    have u := congrArg e₀.symm (h₀ t)
    rw [e₀.symm_apply_apply] at u
    change e₀ (C (e₀.symm (t, 0))) = _
    rw [← u, show C (-t.1, Submodule.inclusion (Finsupp.supported_mono hN) t.2) =
      (-(H t).1, Submodule.inclusion (Finsupp.supported_mono hN) (H t).2) from
      Prod.ext (by exact U₀.map_neg _) (Subtype.ext rfl)]
    exact h₀ (H t)
  have hEB : ∀ t, EB (t, 0) = (H t, 0) := by
    intro t
    have u := congrArg e₁.symm (h₁ t)
    rw [e₁.symm_apply_apply] at u
    change e₁ (P (e₁.symm (t, 0))) = _
    have hQt : P (e t.2.val) = e (Q t.2.val) := LinearMap.congr_fun hComm t.2.val
    rw [← u, map_add, hQt]
    exact h₁ (H t)
  let δ := actualTwoOpenSupportedDifference (U J) (V J) e
  let D₀ : ((S (R := R) (U J) × S (R := R) (N J D)) × A) →ₗ[R]
      ((S (R := R) (U J) × S (R := R) (N J D)) × B) := LinearMap.id.prodMap d
  have hD : D₀.comp EA = EB.comp D₀ := by
    apply LinearMap.ext
    intro x
    change D₀ (e₀ (C (e₀.symm x))) = e₁ (P (e₁.symm (D₀ x)))
    have hDx : D₀ x = e₁ (δ (e₀.symm x)) := by
      simpa only [e₀.apply_symm_apply] using (h (e₀.symm x)).symm
    rw [← h, hDx, e₁.symm_apply_apply]
    exact congrArg e₁ (LinearMap.congr_fun (sourceProjector_comm P Q e hU hV hComm) _)
  obtain ⟨A', B', hA', hAp', hB', hBp', d', eA, eB, he⟩ :=
    actualInvariantTwoOpenDifference_finiteProjectiveModel d H hHH EA EB hEA hEB
      (conjugate_sq e₀ C hCC) (conjugate_sq e₁ P hP) hD
  let EA₀ := actualInvariantCechRangeEquiv e₀ C EA (conjugate_comm e₀ C)
  let EB₀ := actualInvariantCechRangeEquiv e₁ P EB (conjugate_comm e₁ P)
  refine ⟨H.range, A', B', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hA', hAp', hB', hBp', d', EA₀.trans eA, EB₀.trans eB, ?_⟩
  intro x
  change eB (EB₀ (actualLaurentProjectiveTwoOpenDifference P Q e hU hV hComm x)) =
    (LinearMap.id.prodMap d') (eA (EA₀ x))
  rw [← he]
  exact congrArg eB (Subtype.ext (h x.val))

end WP.AlgebraicGeometry
