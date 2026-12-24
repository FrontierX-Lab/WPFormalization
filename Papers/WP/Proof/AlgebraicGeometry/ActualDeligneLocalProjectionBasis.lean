import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogPowerBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneOpenProjectionColumns

/-! Uniform affine test bases around a chosen complex point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}

variable {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

def GivesBasis (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (d : ℕ)
    (v : Fin r → ringOf F) :=
  LinearIndependent R v ∧ Submodule.span R (Set.range v) = actualStablePowerPiece F d

def LocalBasis (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (d : ℕ) (s : R) (u : Fin r → ringOf F) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra R T], IsUnit (algebraMap R T s) →
    GivesBasis (cartesianStableFamily F (Spec.algebraMap R T)) d
      (fun i => pull F (Spec.algebraMap R T) (u i))

theorem exists_localBasis (f : R →+* ℂ)
    (h : ActualStablePowerPresentations F 2) (hd : 2 ≤ d) :
    ∃ s : R, f s ≠ 0 ∧ ∃ (m : ℕ) (u : Fin m → ringOf F), LocalBasis F d s u := by
  classical
  obtain ⟨k,u,E,hu⟩ := h d hd
  obtain ⟨s,hs,m,w,hw⟩ := projected_algebra_basis f E hu.1 (ringOf F) u
  refine ⟨s,hs,m,w,?_⟩
  intro T _ _ ha
  unfold GivesBasis
  refine hw T ha (ringOf (cartesianStableFamily F (Spec.algebraMap R T)))
    (pull F (Spec.algebraMap R T))
    (actualStablePowerPiece (cartesianStableFamily F (Spec.algebraMap R T)) d) ?_
  exact hu.2.2.2 T

end WP.AlgebraicGeometry.MarkedCurves.Deligne
