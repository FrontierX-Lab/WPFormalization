import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFrameScheme
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexUniversalPowerBasis

/-! Affine parameter spaces of bases of the original logarithmic powers. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev M (d : ℕ) := actualZariskiGluedLine (O F A)
  (fun i j => (actualOpenFrameTransition (O F A) A.frame i j).val ^ d)
private abbrev sections {K : Type} [CommRing K] {Y : Scheme.{0}}
    (p : Y ⟶ Spec (CommRingCat.of K)) (N : Y.Modules) :=
  ((affineGroundModuleSheafFunctor p).obj N).obj.obj (op ⊤)

/-- Over an affine local complex base, in every sufficiently high degree,
the sections of each actual Cartesian pullback of the same logarithmic
power have their ordered bases parameterized by a smooth affine scheme
over the original base. The distinguished basis is the pullback of the
same original sections, entry by entry. -/
theorem exists_actualStableLogarithmicFrameScheme (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ d, m ≤ d → ∃ r : ℕ,
      Smooth (Spec.algebraMap R (actualAffineFrameRing R r)) ∧
      (∃ v : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (actualAffineFrameRing R r)),
        v ≫ Spec.algebraMap R (actualAffineFrameRing R r) = 𝟙 _) ∧
      ∃ b : Module.Basis (Fin r) R (sections (q F) (M F A d)),
      ∀ (K : Type) [CommRing K] [Algebra R K] (Y : Scheme.{0}) (a : Y ⟶ X F)
        (p : Y ⟶ Spec (CommRingCat.of K)) (H : IsPullback a p (q F) (Spec.algebraMap R K))
        (N : Y.Modules) (e : (Scheme.Modules.pullback a).obj (M F A d) ≅ N),
        ∃ (b' : Module.Basis (Fin r) K (sections p N)),
          (∀ i, b' i = actualGroundPullbackSection (q F) p a H.w (M F A d) N e.hom ⊤ (b i)) ∧
          Nonempty (({v : Spec (CommRingCat.of K) ⟶
              Spec (CommRingCat.of (actualAffineFrameRing R r)) //
              v ≫ Spec.algebraMap R (actualAffineFrameRing R r) = Spec.algebraMap R K}) ≃
            Module.Basis (Fin r) K (sections p N)) := by
  obtain ⟨m, hm⟩ := exists_actualStableComplexPower_universalBasis F A hRange
  refine ⟨m, fun d hd => ?_⟩
  obtain ⟨r, b, hb⟩ := hm d hd
  refine ⟨r, actualAffineFrameScheme_smooth R r, actualAffineFrameScheme_section R r, b, ?_⟩
  intro K _ _ Y a p H N e
  obtain ⟨b', hb'⟩ := hb K Y a p H N e
  exact ⟨b', hb', ⟨actualAffineFrameSchemeBasisPoints b'⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
