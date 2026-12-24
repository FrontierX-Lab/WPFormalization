import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizedDomain

/-! Points over the nodes of the special target fibre have two distinct normalization lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B] {σ : Type}

abbrev evaluationPoint (v : B →ₐ[K] K) : Spec (CommRingCat.of B) :=
  ⟨RingHom.ker v.toRingHom, RingHom.ker_isPrime _⟩

variable {S N : Scheme.{0}} {n : ℕ}
    (T : PointedPrestableFamily S 0 n) (j : N ⟶ T.curve) (hj : GeneralizingMap j)
    (y : Spec (CommRingCat.of K) ⟶ S) [IsPreimmersion y]
    (a : Spec (CommRingCat.of B) ⟶ pullback (j ≫ T.projection) y) [IsOpenImmersion a]

include hj in
theorem fibre_two_branches (v : B →ₐ[K] K)
    (h : let _ := T.lfp
         induced j T.projection y (a (evaluationPoint v)) ∉
           (pullback.snd T.projection y).smoothLocus) :
    TwoBranches (RingHom.ker v.toRingHom) := by
  let _ := T.lfp
  have : IsReduced (pullback T.projection y) := actualPointedPrestableGeometricFibre_isReduced T y
  have hg := pull_generalizing (induced_pullback j T.projection y) hj
  apply Crossing.primes
  apply Crossing.lift a a.isOpenEmbedding.generalizingMap
  apply Crossing.lift _ hg
  exact genus_zero_crossing _ (T.geometricFibres K y) h

variable (C : Type) [CommRing C] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
    [Algebra C (FractionRing B)] [IsIntegralClosure C B (FractionRing B)]
    [IsScalarTower B C (FractionRing B)]
    [IsNoetherianRing B] [_root_.IsReduced B] [Nontrivial B]

theorem normalized_pairs (v : σ → B →ₐ[K] K) (hv : Function.Injective v)
    (h : ∀ z, TwoBranches (RingHom.ker (v z).toRingHom)) :
    ∃ w : σ × Bool → C →ₐ[K] K, Function.Injective w ∧
      ∀ p b, w p (algebraMap B C b) = v p.1 b := by
  let i := IsScalarTower.toAlgHom K B C
  have hi : i.toRingHom.IsIntegral := fun x => IsIntegralClosure.isIntegral B (FractionRing B) x
  have hu : Function.Injective i := by
    intro x z hxz
    apply IsFractionRing.injective B (FractionRing B)
    rw [IsScalarTower.algebraMap_apply B C (FractionRing B) x,
      IsScalarTower.algebraMap_apply B C (FractionRing B) z]
    exact congrArg (algebraMap C (FractionRing B)) hxz
  exact lift_pairs i hi hu v hv h (fun _ P _ _ => normalization_domain B P)

include hj in
theorem fibre_normalized_pairs (v : σ → B →ₐ[K] K) (hv : Function.Injective v)
    (h : let _ := T.lfp
         ∀ z, induced j T.projection y (a (evaluationPoint (v z))) ∉
           (pullback.snd T.projection y).smoothLocus) :
    ∃ w : σ × Bool → C →ₐ[K] K, Function.Injective w ∧
      ∀ p b, w p (algebraMap B C b) = v p.1 b :=
  normalized_pairs C v hv fun z => fibre_two_branches T j hj y a _ (h z)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
