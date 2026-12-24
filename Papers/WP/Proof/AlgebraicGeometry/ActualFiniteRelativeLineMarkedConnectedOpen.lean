import Papers.WP.Proof.AlgebraicGeometry.ActualFlatMarkedGenericConnectedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineLaurentDifference

/-! A flat marked source of a genuine finite relative-line projection
has connected actual field fibres on a suitable principal generic open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (R K : Type) [CommRing R] [CommRing K] [Algebra R K] :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

set_option maxHeartbeats 1200000 in
-- Use the exact original relative polynomial chart and Laurent overlap.
/-- An original flat marked source finite over the original relative line
has a principal neighbourhood where all its field fibres are connected
and all actual global functions are their ground constants. -/
theorem exists_actualFiniteRelativeLineMarked_connectedOpen
    {K R L : Type} [Field K] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Field L] [Algebra R L] {ρ : Polynomial K →+* R} {X : Scheme.{0}}
    (f : X ⟶ Line K R ρ) [IsFinite f] [Flat (f ≫ toBase K R ρ)]
    (m : Spec (CommRingCat.of R) ⟶ X) (hm : m ≫ f ≫ toBase K R ρ = 𝟙 _)
    (hRL : Function.Injective (algebraMap R L))
    (hC : Function.Surjective (constants (pullback.snd (f ≫ toBase K R ρ) (scalar R L)))) :
    ∃ (a : R), a ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra (Localization.Away a) F],
        let v := scalar (Localization.Away a) F ≫ scalar R (Localization.Away a)
        ConnectedSpace ↥(pullback (f ≫ toBase K R ρ) v) ∧
          Function.Bijective (constants (pullback.snd (f ≫ toBase K R ρ) v)) := by
  let q := f ≫ toBase K R ρ
  let U (i : Bool) := f ⁻¹ᵁ (polynomialChart K R ρ i).opensRange
  have hU : iSup U = ⊤ := f.iSup_preimage_eq_top (twoChartCover K R ρ).iSup_opensRange
  have hAff (i : Bool) : IsAffineOpen (U i) :=
    (isAffineOpen_opensRange (polynomialChart K R ρ i)).preimage f
  have hW : IsAffineOpen (U false ⊓ U true) := by
    change IsAffineOpen (f ⁻¹ᵁ (polynomialChart K R ρ false).opensRange ⊓
      f ⁻¹ᵁ (polynomialChart K R ρ true).opensRange)
    rw [← f.preimage_inf, ← laurentOverlap_range]
    exact (isAffineOpen_opensRange (laurentOverlap ρ)).preimage f
  let O := SheafOfModules.unit X.ringCatSheaf
  let E : SheafOfModules.free (R := X.ringCatSheaf) PUnit ≅ O :=
    coproductUniqueIso (fun _ : PUnit ↦ O)
  let : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso E inferInstance
  let W (_ : PUnit) : X.Opens := ⊤
  have hCover : iSup W = ⊤ := by simp [W]
  let G := (affineGroundModuleSheafFunctor q).obj O
  let : Module.Finite R (G.obj.obj (op (U false ⊓ U true)) ⧸
      (actualTwoOpenDifference G U).range) :=
    actualFiniteRelativeProjectiveLine_framedModule_twoOpenDifference_finiteQuotient f O W
      (fun _ => Iso.refl _) hCover
  exact exists_actualFlatMarkedTwoOpenGeneric_connected q m hm U hU hAff hW hRL hC

end WP.AlgebraicGeometry.MarkedCurves
