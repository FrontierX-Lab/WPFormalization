import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryBaseProj
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneAffinePositiveBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePrimeFibreCechCover

/-! Relative positive logarithmic sections on the original arbitrary-base stable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(F.prestable.curve, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev Z := Spec (CommRingCat.of R)
private abbrev P (z : Z (R := R)) (i) := (q F).fiberι z ⁻¹ᵁ O F A i
private abbrev v (z : Z (R := R)) :=
  actualZariskiGluedLine_restrictTransition (O F A) (u F A) ((q F).fiberι z)
private abbrev S (z : Z (R := R)) (d : ℕ) := actualZariskiLinePowerSections (P F A z) (v F A z) d
private abbrev V (z : Z (R := R)) {d : ℕ} (s : S F A z d) :=
  actualZariskiLinePowerSections_nonvanishing (P F A z) (v F A z) s
private abbrev CechAtPrime (z : Z (R := R)) (d : ℕ) :=
  actualRankOnePrimeLocalOrderedCech (q F) (O F A) A.frame A.covers z d

set_option maxHeartbeats 950000 in
-- The local and geometric fibre complexes retain the original power transition coefficients.
/-- Perfect models on the actual prime-local logarithmic powers, eventual positive
exactness on the geometric fibres, and affine positive covers of the residue
fibres give the actual affine positive cover over the original arbitrary base. -/
theorem actualStableLogarithmicProj_affinePositiveCover_of_finiteProjectiveModels_arbitraryBase
    (m : Z (R := R) → ℕ)
    (hModel : ∀ z d, m z ≤ d →
      ∃ (P : CochainComplex (ModuleCat.{0} (Localization.AtPrime z.asIdeal)) ℤ)
        (b : ℕ) (model : P ⟶ (CechAtPrime F A z d).extend ComplexShape.embeddingUpNat),
        QuasiIso model ∧ (∀ n : ℤ, (b : ℤ) ≤ n → Subsingleton (P.X n)) ∧
        (∀ n, Module.Finite (Localization.AtPrime z.asIdeal) (P.X n)) ∧
        (∀ n, Module.Projective (Localization.AtPrime z.asIdeal) (P.X n)))
    (hEx : ∀ z d, m z ≤ d → actualOrderedCechPositiveExact
      (actualRankOnePrimeGeometricOrderedCech (q F) (O F A) A.frame A.covers z d))
    (hFibre : ∀ z (x : (q F).fiber z), ∃ (d : ℕ) (_ : 0 < d) (s : S F A z d),
      IsAffineOpen (V F A z s) ∧ x ∈ V F A z s) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  let : IsProper (q F) := F.prestable.proper
  let : Flat (q F) := F.prestable.flat
  have hAff (i : Fin A.size) : IsAffineOpen (O F A i) := (A.opens i).property
  have hRes (z : Z (R := R)) (d : ℕ) (hm : m z ≤ d) :=
    actualRankOnePrimeResidueOrderedCech_positiveExact_of_algebraicClosure
      (q F) (O F A) A.frame A.covers hAff z d (hEx z d hm)
  have ha (z : Z (R := R)) (i) : IsAffineOpen (P F A z i) := by
    let : IsAffineHom ((q F).fiberι z) := MorphismProperty.of_isPullback
      (P := @IsAffineHom)
      (IsPullback.of_hasPullback (q F) ((Z (R := R)).fromSpecResidueField z)).flip inferInstance
    exact (hAff i).preimage ((q F).fiberι z)
  have haTop (z : Z (R := R)) (i) : IsAffineOpen (⊤ ⊓ P F A z i) := by
    rw [top_inf_eq]
    exact ha z i
  let p (z : Z (R := R)) := (q F).fiberToSpecResidueField z
  let (z : Z (R := R)) : IsProper (p z) := by
    change IsProper (pullback.snd (q F) ((Z (R := R)).fromSpecResidueField z))
    infer_instance
  have hab (z : Z (R := R)) (i j) : IsAffineOpen (⊤ ⊓ (P F A z i ⊓ P F A z j)) := by
    let : ((q F).fiber z).IsSeparated := ⟨by rw [← terminal.comp_from (p z)]; infer_instance⟩
    rw [top_inf_eq]
    exact (ha z i).inf (ha z j)
  have hUnit (z : Z (R := R)) (i j) : IsUnit (v F A z i j) :=
    (actualOpenFrameTransition (O F A) A.frame i j).isUnit.map
      (((q F).fiberι z).app (O F A i ⊓ O F A j)).hom
  have hFin (z : Z (R := R)) (d : ℕ) (hm : m z ≤ d) :
      actualRankOnePrimeLocalOrderedCech_positiveFinite (q F) (O F A) A.frame A.covers z d := by
    obtain ⟨P, b, e, hq, hb, hf, hp⟩ := hModel z d hm
    let : QuasiIso e := hq
    exact actualRankOnePrimeLocalOrderedCech_positiveFinite_of_finiteProjectiveModel
      (q F) (O F A) A.frame A.covers hAff z d e b hb hf hp (hRes z d hm)
  apply actualRankOneSectionProj_affinePositiveCover_of_primeFibreOrderedCech (q F) (O F A)
    A.frame A.covers hAff m hFin hRes
  · intro z x
    obtain ⟨d, hd, hm, s, hs, -⟩ :=
      actualZariskiLinePowerSections_basis_of_affinePositiveSubcover (P F A z) (v F A z)
        (haTop z) (hab z) (hUnit z) (p z) (hFibre z) (m z)
        (show x ∈ (⊤ : ((q F).fiber z).Opens) from trivial)
    exact ⟨d, hd, hm, s, hs⟩
  · intro z x y hxy
    exact actualZariskiLinePowerSections_separates_of_affinePositiveSubcover (P F A z) (v F A z)
      (haTop z) (hab z) (hUnit z) (p z) (hFibre z) (m z) hxy

end WP.AlgebraicGeometry.MarkedCurves
