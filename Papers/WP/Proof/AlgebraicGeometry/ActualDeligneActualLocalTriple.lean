import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneOpenProjectionColumns
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLogarithmicPairing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPrincipalPowerPresentations

/-! Unconditional bases in degrees two through four over a local complex algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic

variable {R T : Type} [CommRing R] [CommRing T] {g n d : ℕ}

theorem local_basis_of_test [IsLocalRing R] [Algebra T R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (hf : ActualStablePowerPresentations F 2) (hd : 2 ≤ d) :
    ∃ r, Nonempty (SectionBasis (cartesianStableFamily F (Spec.algebraMap T R)) d r) := by
  obtain ⟨k,u,E,hu⟩ := hf d hd
  let f := (IsLocalRing.residue R).comp (algebraMap T R)
  obtain ⟨s,hs,m,w,hw⟩ := projected_algebra_basis f E hu.1 (ringOf F) u
  have ha := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (show IsLocalRing.residue R (algebraMap T R s) ≠ 0 from hs)
  let G := cartesianStableFamily F (Spec.algebraMap T R)
  obtain ⟨hi,hspan⟩ := hw R ha (ringOf G) (pull F (Spec.algebraMap T R))
    (actualStablePowerPiece G d) (hu.2.2.2 R)
  exact ⟨m,⟨⟨_,hi,hspan⟩⟩⟩

variable [IsLocalRing R] [Algebra ℂ R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

theorem local_basis (hr : 2 < 2 * g + n) (hd : 2 ≤ d) :
    ∃ r, Nonempty (SectionBasis F d r) := by
  obtain ⟨s,hs,hF⟩ := exists_actualStableComplexPower_principalOpenUniformIdempotents F hr
    (IsLocalRing.closedPoint R)
  have h : IsUnit ((RingHom.id R) s) := IsLocalRing.notMem_maximalIdeal.mp hs
  let U := Localization.Away s
  let : Algebra U R := (IsLocalization.Away.lift s h).toAlgebra
  let p := Spec.algebraMap R U
  let j := Spec.algebraMap U R
  have hj : j ≫ p = 𝟙 _ := by
    have he : (algebraMap U R).comp (algebraMap R U) = RingHom.id R :=
      IsLocalization.Away.lift_comp s h
    unfold j p Spec.algebraMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, he]
    exact Spec.map_id _
  obtain ⟨r,⟨w⟩⟩ := local_basis_of_test (R := R) (cartesianStableFamily F p) hF hd
  let e := (cartesianStableFamilyComposition p j).app F ≪≫
    eqToIso (congrArg (cartesianStableFamily F) hj) ≪≫ cartesianStableFamilyIdentity.app F
  exact ⟨r,⟨w.move e⟩⟩

theorem local_triple (hr : 2 < 2 * g + n) : Nonempty (Triple F) := by
  obtain ⟨i,⟨x⟩⟩ := local_basis (d := 2) F hr le_rfl
  obtain ⟨j,⟨y⟩⟩ := local_basis (d := 3) F hr (by decide)
  obtain ⟨k,⟨z⟩⟩ := local_basis (d := 4) F hr (by decide)
  exact ⟨⟨i,j,k,x,y,z⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
