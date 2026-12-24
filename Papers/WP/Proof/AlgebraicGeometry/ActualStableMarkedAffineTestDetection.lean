import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedPowerCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedHighDegreeDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniversalSections

/-! The sections of the original family detect marked arrows tested
over arbitrary affine schemes, including nonflat scalar extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem extOnScalars {R K M N W : Type} [CommRing R] [CommRing K] [Algebra R K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module K N] [AddCommGroup W] [Module K W]
    (L : K ⊗[R] M →ₗ[K] N) (hL : Function.Surjective L) (f g : N ≃ₗ[K] W)
    (h : ∀ x, f (L (1 ⊗ₜ[R] x)) = g (L (1 ⊗ₜ[R] x))) : f = g := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨z, rfl⟩ := hL y
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul k x =>
    have he : k ⊗ₜ[R] x = k • ((1 : K) ⊗ₜ[R] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he, map_smul, map_smul, map_smul, h x]

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev L (d : ℕ) := actualZariskiGluedLine (O F A)
  (fun i j => (actualOpenFrameTransition (O F A) A.frame i j).val ^ d)

variable (K : Type) [CommRing K] [Algebra R K]

private abbrev G := cartesianStableFamily F (Spec.algebraMap R K)
private abbrev D := actualStableLogarithmicFramesOfBaseChange F A (Spec.algebraMap R K)

/-- The exact tensor comparison into the homogeneous component of the
cartesian family in the induced logarithmic frames. -/
def actualStableMarkedTestTensor (d : ℕ) :
    K ⊗[R] actualStableLogarithmicPowerSections A d →ₗ[K]
      actualStableLogarithmicPowerSections (D F A K) d :=
  actualGroundPullbackSectionTensor (q F) (q (G F K))
    (pullback.fst (q F) (Spec.algebraMap R K)) pullback.condition
    (L F A d) (L (G F K) (D F A K) d)
    (actualStableLogarithmicFramedPower_baseChangeIso F A (Spec.algebraMap R K) d).hom ⊤

set_option maxHeartbeats 1700000 in
-- The cutoff is chosen on the original base before quantifying over test algebras.
/-- In any sufficiently high tail, it suffices to compare pullbacks
of original sections on every affine test scheme. -/
theorem exists_actualStableMarkedIso_affineTestDetection [IsLocalRing R] [Algebra ℂ R]
    (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ l, m ≤ l → ∀ (T : Type) [CommRing T] [Algebra R T]
      (H : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
      (B : ActualStableLogarithmicFiniteFramesArbitraryBase H)
      (a b : MarkedFamilyIso H.prestable.projection (G F T).prestable.projection
        H.prestable.marks (G F T).prestable.marks),
      (∀ d, l ≤ d → ∀ x : actualStableLogarithmicPowerSections A d,
        actualStableMarkedPowerPullback (D F A T) B d a
          (actualStableMarkedTestTensor F A T d (1 ⊗ₜ[R] x)) =
        actualStableMarkedPowerPullback (D F A T) B d b
          (actualStableMarkedTestTensor F A T d (1 ⊗ₜ[R] x))) → a = b := by
  obtain ⟨m, hm⟩ := exists_actualStableComplexLogarithmicPower_localUniversalSections F A hRange
  refine ⟨m, ?_⟩
  intro l hl T _ _ H B a b h
  let : Algebra ℂ T := ((algebraMap R T).comp (algebraMap ℂ R)).toAlgebra
  apply actualStableMarkedIso_ext_highLogarithmicPowers (D F A T) B hRange a b l
  intro d hd
  apply actualStableMarkedPowerPullback_agreement (D F A T) B d a b
  refine extOnScalars (actualStableMarkedTestTensor F A T d) ?_ _ _ (h d hd)
  let j := Spec.algebraMap R T
  exact ((hm d (hl.trans hd)).2 T _ _ _ (IsPullback.of_hasPullback (q F) j)
    _ (actualStableLogarithmicFramedPower_baseChangeIso F A j d)).surjective

end WP.AlgebraicGeometry.MarkedCurves
