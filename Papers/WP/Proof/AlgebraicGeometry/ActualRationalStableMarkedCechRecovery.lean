import Papers.WP.Proof.AlgebraicGeometry.ActualRationalStableMarkedCechEffectivity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCechRecoveryCompatibility

/-! The recovered original stable marked family induces the original
transition on the actual fppf overlap of the cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X : Scheme.{0}} {g n : ℕ}
    (G : StableMarkedCurveFamily T g n) (p : X ⟶ S) (u : T ⟶ S)

local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "projection" => G.prestable.projection

set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
-- Recover the literal Cartesian curve, ordered sections and overlap.
/-- The original marked Čech datum descends if its total scheme has a compatible
Cartesian recovery. The recovered transition equals the original one. -/
theorem exists_original_stableMarkedFamily_compatible_of_fppf_totalCechRecovery
    (qS : S ⟶ Spec (CommRingCat.of ℚ)) [Surjective u] [Flat u]
    [LocallyOfFinitePresentation u]
    (a : cartesianStableFamily G leftLeg ≅ cartesianStableFamily G rightLeg)
    (e : G.prestable.curve ≅ pullback p u) (he : e.hom ≫ pullback.snd p u = projection)
    (h : a.hom.iso.hom ≫ pullback.fst projection rightLeg ≫ e.hom ≫ pullback.fst p u =
      pullback.fst projection leftLeg ≫ e.hom ≫ pullback.fst p u) :
    ∃ (H : StableMarkedCurveFamily S g n) (hX : H.prestable.curve = X)
      (b : G ≅ cartesianStableFamily H u),
      H.prestable.projection = eqToHom hX ≫ p ∧
        (cartesianStableFamilyFunctor leftLeg).mapIso b ≪≫ stableMarkedCartesianCechTransition u H =
          a ≪≫ (cartesianStableFamilyFunctor rightLeg).mapIso b := by
  let m (i : Fin n) := G.prestable.marks i ≫ e.hom
  have hm (i : Fin n) : m i ≫ pullback.snd p u = 𝟙 T := by
    rw [show m i = G.prestable.marks i ≫ e.hom from rfl, Category.assoc, he,
      G.prestable.section_eq]
  have hMark (i : Fin n) :
      leftLeg ≫ m i ≫ pullback.fst p u = rightLeg ≫ m i ≫ pullback.fst p u := by
    simpa only [m, Category.assoc] using cartesianMarks_compatible_of_totalCechProjection
      projection leftLeg rightLeg (e.hom ≫ pullback.fst p u)
      G.prestable.marks G.prestable.section_eq a.hom h i
  obtain ⟨s, ⟨hs, hRead⟩, _⟩ := existsUnique_original_cartesianMarks_of_fppf p u m hm hMark
  let a' : MarkedFamilyIso projection (pullback.snd p u) G.prestable.marks
      (cartesianMarks p u s hs) := ⟨e, he, fun i => (hRead i).symm⟩
  let J := stableMarkedCurveFamilyOfMarkedIso G (pullback.snd p u) (cartesianMarks p u s hs) a'
  let : IsProper (pullback.snd p u) := J.prestable.proper
  let : Flat (pullback.snd p u) := J.prestable.flat
  let : LocallyOfFinitePresentation (pullback.snd p u) := J.prestable.lfp
  let : GeometricallyConnected (pullback.snd p u) := J.prestable.connected
  let : GeometricallyReduced (pullback.snd p u) := J.prestable.reduced
  let A := pointedPrestableFamilyOfRationalFppfPullback qS p u s hs
    J.prestable.geometricFibres J.prestable.disjoint J.prestable.smoothMarks
  let H : StableMarkedCurveFamily S g n :=
    ⟨A, geometricAutomorphisms_finite_descends A u J.stable⟩
  let b : G ≅ cartesianStableFamily H u :=
    { hom := a'
      inv := a'.symm
      hom_inv_id := MarkedFamilyIso.ext_iso (Iso.ext a'.iso.hom_inv_id)
      inv_hom_id := MarkedFamilyIso.ext_iso (Iso.ext a'.iso.inv_hom_id) }
  refine ⟨H, rfl, b, (Category.id_comp p).symm, ?_⟩
  exact stableMarkedCechTransition_compatible_of_totalProjection u H G b a h

end WP.AlgebraicGeometry.MarkedCurves
