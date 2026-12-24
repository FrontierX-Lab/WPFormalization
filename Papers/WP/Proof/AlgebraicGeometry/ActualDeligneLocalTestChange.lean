import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePulledBasisTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneActualLocalTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogarithmicFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneOpenPowerFrame

/-! A functorial basis after a test over the local algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D] {g n d : ℕ}

theorem near_field {K : Type} [Field K]
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n} (f : R →+* K)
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

theorem basis_surviving_test [IsLocalRing R] [Algebra T R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (hf : ActualStablePowerPresentations F 2) (hd : 2 ≤ d) :
    ∃ r : ℕ, Nonempty (PowerFrame (cartesianStableFamily F (Spec.algebraMap T R)) d r) := by
  let f := (IsLocalRing.residue R).comp (algebraMap T R)
  obtain ⟨s,hs,m,w,hw⟩ := near_field f hf hd
  have ha := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (show IsLocalRing.residue R (algebraMap T R s) ≠ 0 from hs)
  have hp : IsUnit ((Spec.preimage (Spec.algebraMap T R)).hom s) := by
    rw [Spec.algebraMap, Spec.preimage_map]
    exact ha
  exact ⟨m,⟨hw.frameOn (Spec.algebraMap T R) hp⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
