import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalTestChange

/-! Local complex bases carry frames in every positive stable degree above one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open ArbitraryLogarithmic

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D] {g n d : ℕ}

variable {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {r : ℕ} (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))

theorem local_powerFrame [IsLocalRing R] [Algebra ℂ R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hr : 2 < 2 * g + n) (hd : 2 ≤ d) :
    ∃ m, Nonempty (PowerFrame F d m) := by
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
  obtain ⟨m,⟨w⟩⟩ := basis_surviving_test (R := R) (cartesianStableFamily F p) hF hd
  let e := (cartesianStableFamilyComposition p j).app F ≪≫
    eqToIso (congrArg (cartesianStableFamily F) hj) ≪≫ cartesianStableFamilyIdentity.app F
  exact ⟨m,⟨PowerFrame.move (G := F) w e⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
