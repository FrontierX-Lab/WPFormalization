import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPowerFinite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.LocalRing.Module

/-! Finite bases of actual high logarithmic powers and their
transport to every affine test scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev M (d : ℕ) := actualZariskiGluedLine (O F A)
  (fun i j => (actualOpenFrameTransition (O F A) A.frame i j).val ^ d)
private abbrev V (d : ℕ) :=
  ((affineGroundModuleSheafFunctor (q F)).obj (M F A d)).obj.obj (op ⊤)

/-- Every sufficiently high logarithmic power has an actual finite basis
whose pullbacks give a basis on every affine scalar extension. -/
theorem exists_actualStableComplexPower_universalBasis (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ d, m ≤ d → ∃ r : ℕ, ∃ b : Module.Basis (Fin r) R (V F A d),
      ∀ (K : Type) [CommRing K] [Algebra R K] (Y : Scheme.{0}) (a : Y ⟶ X F)
        (p : Y ⟶ Spec (CommRingCat.of K)) (H : IsPullback a p (q F) (Spec.algebraMap R K))
        (N : Y.Modules) (e : (Scheme.Modules.pullback a).obj (M F A d) ≅ N),
        ∃ b' : Module.Basis (Fin r) K
          (((affineGroundModuleSheafFunctor p).obj N).obj.obj (op ⊤)),
          ∀ i, b' i = actualGroundPullbackSection (q F) p a H.w (M F A d) N e.hom ⊤ (b i) := by
  obtain ⟨m, hm⟩ := exists_actualStableComplexLogarithmicPower_localUniversalSections F A hRange
  obtain ⟨k, hk⟩ := exists_actualStableComplexPower_finite F A hRange
  refine ⟨max k m, ?_⟩
  intro d hd
  obtain ⟨hdk, hdm⟩ := max_le_iff.mp hd
  let : Module.Finite R (V F A d) := hk d hdk
  let : Module.Flat R (V F A d) := (hm d hdm).1
  let : Module.Free R (V F A d) := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis R (V F A d)
  refine ⟨_, b, ?_⟩
  intro K _ _ Y a p H N e
  let E := LinearEquiv.ofBijective _ ((hm d hdm).2 K Y a p H N e)
  refine ⟨(b.baseChange K).map E, ?_⟩
  intro i
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  change actualGroundPullbackSectionTensor (q F) p a H.w (M F A d) N e.hom ⊤ (1 ⊗ₜ[R] b i) = _
  rw [actualGroundPullbackSectionTensor_tmul, one_smul]

end WP.AlgebraicGeometry.MarkedCurves
