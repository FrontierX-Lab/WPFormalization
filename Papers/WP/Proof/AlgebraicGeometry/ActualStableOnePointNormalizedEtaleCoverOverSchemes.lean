import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFixedNormalizedEtaleAtlas
import Mathlib.AlgebraicGeometry.Cover.Open

/-! The fixed normalized Weierstrass charts cover the original stable family over any complex
scheme. The marking comparison uses the original iterated Cartesian projections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Every original one-pointed genus-one stable family over a scheme over ℂ has an
actual étale cover by pullbacks of the same two fixed normalized chart families. -/
theorem exists_actualStableOnePoint_fixedNormalizedEtaleCover_overScheme_overComplex
    {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 1 1) :
    ∃ U : Scheme.Cover.{0, 0} Scheme.etalePrecoverage S,
      ∀ i : U.I₀, ∃ (b : Bool)
        (w : U.X i ⟶ Spec (CommRingCat.of (Polynomial ℂ))),
        w ≫ actualOnePointNormalizedChartGround = U.f i ≫ p ∧
        Nonempty (cartesianStableFamily F (U.f i) ≅
          cartesianStableFamily (actualOnePointFixedNormalizedEtaleChart b) w) := by
  classical
  let A := S.affineOpenCover
  let G (i : A.I₀) := cartesianStableFamily F (A.f i)
  have h (i : A.I₀) :
      ∃ V : Scheme.Cover.{0, 0} (Scheme.precoverage @Etale) (Spec (A.X i)),
      ∀ j : V.I₀, ∃ (b : Bool)
        (w : V.X j ⟶ Spec (CommRingCat.of (Polynomial ℂ))),
        w ≫ actualOnePointNormalizedChartGround = V.f j ≫ A.f i ≫ p ∧
        Nonempty (cartesianStableFamily (G i) (V.f j) ≅
          cartesianStableFamily (actualOnePointFixedNormalizedEtaleChart b) w) := by
    let f := Spec.preimage (A.f i ≫ p)
    let α : Algebra ℂ (A.X i) := f.hom.toAlgebra
    let : Algebra ℂ (A.X i) := α
    have hf : Spec.map (CommRingCat.ofHom (algebraMap ℂ (A.X i))) = A.f i ≫ p := by
      change Spec.map f = A.f i ≫ p
      exact Spec.map_preimage _
    obtain ⟨V, hV⟩ := @exists_actualStableOnePoint_fixedNormalizedEtaleCover
      (A.X i) (inferInstanceAs (CommRing (A.X i))) α (G i)
    refine ⟨V, fun j => ?_⟩
    obtain ⟨b, w, hw, E⟩ := hV j
    exact ⟨b, w, hw.trans (congrArg (V.f j ≫ ·) hf), E⟩
  choose V hV using h
  let J := Σ i : A.I₀, (V i).I₀
  let Z (j : J) := (V j.1).X j.2
  let q (j : J) : Z j ⟶ S := (V j.1).f j.2 ≫ A.f j.1
  have hCover (x : S) : ∃ j : J, x ∈ Set.range (q j) := by
    obtain ⟨i, y, rfl⟩ := A.openCover.exists_eq x
    obtain ⟨j, z, rfl⟩ := (V i).exists_eq y
    exact ⟨⟨i, j⟩, z, rfl⟩
  let U : Scheme.Cover.{0, 0} Scheme.etalePrecoverage S :=
    Scheme.Cover.mkOfCovers (P := @Etale) J Z q hCover (fun _ => inferInstance)
  refine ⟨U, ?_⟩
  intro j
  obtain ⟨b, w, hw, ⟨E⟩⟩ := hV j.1 j.2
  let D := iteratedCartesianMarkedIso F.prestable.projection (A.f j.1) ((V j.1).f j.2)
    F.prestable.marks F.prestable.section_eq
  let H : cartesianStableFamily F (U.f j) ⟶
      cartesianStableFamily (actualOnePointFixedNormalizedEtaleChart b) w :=
    D.symm.trans E.hom
  refine ⟨b, w, ?_, ⟨asIso H⟩⟩
  change w ≫ actualOnePointNormalizedChartGround = ((V j.1).f j.2 ≫ A.f j.1) ≫ p
  exact hw.trans (Category.assoc _ _ _).symm

/-- Every original stable family admits an actual normalized étale cover. -/
theorem exists_actualStableOnePoint_fixedNormalizedEtaleCover_overScheme
    {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S 1 1) :
    ∃ U : Scheme.Cover.{0, 0} Scheme.etalePrecoverage S,
      ∀ i : U.I₀, ∃ (b : Bool)
        (w : U.X i ⟶ Spec (CommRingCat.of (Polynomial ℂ))),
        Nonempty (cartesianStableFamily F (U.f i) ≅
          cartesianStableFamily (actualOnePointFixedNormalizedEtaleChart b) w) := by
  obtain ⟨U, hU⟩ := exists_actualStableOnePoint_fixedNormalizedEtaleCover_overScheme_overComplex p F
  refine ⟨U, fun i => ?_⟩
  obtain ⟨b, w, _, E⟩ := hU i
  exact ⟨b, w, E⟩

end WP.AlgebraicGeometry.MarkedCurves
