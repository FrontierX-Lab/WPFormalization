import Papers.WP.Proof.AlgebraicGeometry.ActualRationalMarkedSmoothReflection
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedProjectionDescent
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedGeometricStabilityDescent

/-! Reflect every stability condition on the actual descended marked
scheme over a rational base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An actual descended rational scheme with its original ordered
sections meets all prestable conditions when its fppf pullback does. -/
def pointedPrestableFamilyOfRationalFppfPullback {S T X : Scheme.{0}} {genus n : ℕ}
    (qS : S ⟶ Spec (CommRingCat.of ℚ)) (p : X ⟶ S)
    (u : T ⟶ S) [Surjective u] [Flat u] [LocallyOfFinitePresentation u]
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    [IsProper (pullback.snd p u)] [Flat (pullback.snd p u)]
    [LocallyOfFinitePresentation (pullback.snd p u)]
    [GeometricallyConnected (pullback.snd p u)] [GeometricallyReduced (pullback.snd p u)]
    (hFibres : ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ T),
      PrestableFieldFibre (pullback.snd (pullback.snd p u) y) genus)
    (hDisjoint : Pairwise (fun i j => Disjoint (Set.range (cartesianMarks p u s hs i))
      (Set.range (cartesianMarks p u s hs j))))
    (hSmooth : ∀ i, SmoothSectionNeighbourhood (pullback.snd p u) (cartesianMarks p u s hs i)) :
    PointedPrestableFamily S genus n := by
  let hProjection := prestableProjectionProperties_descend_fppf p u
  let _ : IsProper p := hProjection.1
  let _ : Flat p := hProjection.2.1
  let _ : LocallyOfFinitePresentation p := hProjection.2.2.1
  exact {
    curve := X
    projection := p
    proper := hProjection.1
    flat := hProjection.2.1
    lfp := hProjection.2.2.1
    connected := hProjection.2.2.2.1
    reduced := hProjection.2.2.2.2
    geometricFibres := allPrestableFieldFibres_descend_over_rationals qS p u hFibres
    marks := s
    section_eq := hs
    disjoint := cartesianMarks_disjoint_descends p u s hs hDisjoint
    smoothMarks := fun i => originalRationalMarkSmoothNeighbourhood qS p u s hs i (hSmooth i) }

/-- Recover the complete stability conditions of the original rational
family once the actual total scheme and sections have descended. -/
theorem exists_stableMarkedCurveFamily_of_rational_fppf_pullback
    {S T X : Scheme.{0}} {genus n : ℕ}
    (qS : S ⟶ Spec (CommRingCat.of ℚ)) (p : X ⟶ S)
    (u : T ⟶ S) [Surjective u] [Flat u] [LocallyOfFinitePresentation u]
    (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    (G : StableMarkedCurveFamily T genus n)
    (hCurve : G.prestable.curve = pullback p u)
    (hProjection : eqToHom hCurve.symm ≫ G.prestable.projection = pullback.snd p u)
    (hMarks : ∀ i, G.prestable.marks i ≫ eqToHom hCurve = cartesianMarks p u s hs i) :
    ∃ (F : StableMarkedCurveFamily S genus n) (hX : F.prestable.curve = X),
      F.prestable.projection = eqToHom hX ≫ p ∧
      (∀ i, F.prestable.marks i ≫ eqToHom hX = s i) ∧
      Nonempty (cartesianStableFamily F u ≅ G) := by
  rcases G with ⟨⟨Y, q, hProper, hFlat, hFp, hConn, hRed, hFibres, m, hSection,
    hDisjoint, hSmooth⟩, hStable⟩
  dsimp only at hCurve hProjection hMarks
  subst Y
  simp only [eqToHom_refl, Category.id_comp] at hProjection
  subst q
  simp only [eqToHom_refl, Category.comp_id] at hMarks
  have hm := funext hMarks
  subst m
  let _ := hProper
  let _ := hFlat
  let _ := hFp
  let _ := hConn
  let _ := hRed
  let A := pointedPrestableFamilyOfRationalFppfPullback qS p u s hs hFibres hDisjoint hSmooth
  let F : StableMarkedCurveFamily S genus n :=
    ⟨A, geometricAutomorphisms_finite_descends A u hStable⟩
  refine ⟨F, rfl, by simp [F, A, pointedPrestableFamilyOfRationalFppfPullback],
    fun i => by simp [F, A, pointedPrestableFamilyOfRationalFppfPullback], ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact MarkedFamilyIso.refl _ _
  · exact MarkedFamilyIso.refl _ _
  · apply MarkedFamilyIso.ext_iso
    rfl
  · apply MarkedFamilyIso.ext_iso
    rfl

end WP.AlgebraicGeometry.MarkedCurves
