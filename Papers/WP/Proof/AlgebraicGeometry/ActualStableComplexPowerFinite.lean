import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniversalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeLineSurjectiveSections
import Mathlib.RingTheory.Finiteness.Descent

/-! Finite generation of the actual high logarithmic powers over
arbitrary local complex algebras by faithful flat descent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Polynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev M (d : ℕ) := actualZariskiGluedLine (O F A) (fun i j => u F A i j ^ d)
private abbrev V (d : ℕ) :=
  ((affineGroundModuleSheafFunctor (q F)).obj (M F A d)).obj.obj (op ⊤)

private def frame (d : ℕ) (i : Fin A.size) :
    (M F A d).over (O F A i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O F A i)) := by
  refine actualZariskiGluedLine_overFrame (O F A) (fun a b => u F A a b ^ d) ?_ ?_ i
  · intro a
    rw [map_pow, actualOpenFrameTransition_diagonal (O F A) A.frame a, one_pow]
  · intro a b c
    dsimp only
    rw [map_pow, map_pow, map_pow, ← mul_pow,
      actualOpenFrameTransition_cocycle (O F A) A.frame a b c inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

section Local

variable [IsLocalRing R] [Algebra ℚ R]

set_option maxHeartbeats 1800000 in
-- The two charts are those of the given projection, including its closed fibre.
private theorem finiteOnProjection (hRange : 2 < 2 * g + n)
    {ρ : Polynomial ℚ →+* R} (f : X F ⟶ Line ℚ R ρ) [IsFinite f]
    (hf : f ≫ toBase ℚ R ρ = q F) :
    ∃ m : ℕ, ∀ d, m ≤ d → Module.Finite R (V F A d) := by
  obtain ⟨m, hm⟩ := exists_actualStableLogarithmicClosedFibre_nativeH1_zero F A hRange
  refine ⟨m, ?_⟩
  intro d hd
  let p := f ≫ toBase ℚ R ρ
  let : Flat p := by rw [show p = q F from hf]; exact F.prestable.flat
  let : LocallyOfFinitePresentation p := by rw [show p = q F from hf]; exact F.prestable.lfp
  let L := M F A d
  let : L.IsLocallyFree := actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  let U (b : Bool) := f ⁻¹ᵁ (polynomialChart ℚ R ρ b).opensRange
  have hCover : iSup U = ⊤ := f.iSup_preimage_eq_top (twoChartCover ℚ R ρ).iSup_opensRange
  have hAff (b : Bool) : IsAffineOpen (U b) :=
    (isAffineOpen_opensRange (polynomialChart ℚ R ρ b)).preimage f
  have hOverlap : IsAffineOpen (U false ⊓ U true) := by
    rw [← f.preimage_inf, ← laurentOverlap_range]
    exact (isAffineOpen_opensRange (laurentOverlap ρ)).preimage f
  let W := (affineGroundModuleSheafFunctor p).obj L
  let : Module.Flat R (W.obj.obj (op (U false ⊓ U true))) :=
    actualGroundAffineFramedModule_flat p L (O F A) (frame F A d) A.covers _ hOverlap
  let : Module.Finite R (W.obj.obj (op (U false ⊓ U true)) ⧸ (actualTwoOpenDifference W U).range) :=
    actualFiniteRelativeProjectiveLine_framedModule_twoOpenDifference_finiteQuotient
      f L (O F A) (frame F A d) A.covers
  let r := Spec.algebraMap R (IsLocalRing.ResidueField R)
  let j := pullback.fst (q F) r
  let Z := pullback (q F) r
  let := structureHasExt Z
  have H : IsPullback j (pullback.snd (q F) r) p r := by
    rw [show p = q F from hf]
    exact IsPullback.of_hasPullback _ _
  let e := actualZariskiLinePower_pullbackIso (O F A) A.frame j A.covers d
  have hs : Function.Surjective (actualTwoOpenDifference W U) :=
    actualGroundTwoOpenDifference_surjective_of_residueH1_zero L _ e.hom U H hCover hAff
      hOverlap (hm d hd)
  unfold V
  rw [← hf]
  exact actualFiniteRelativeLine_globalSections_finite_of_surjective
    f L (O F A) (frame F A d) A.covers hs

end Local

set_option maxHeartbeats 1200000 in
-- Descend the module via the actual framed power isomorphism, before choosing bases.
/-- The original section modules are finite in all sufficiently high degrees
for every local complex algebra and every stable type. -/
theorem exists_actualStableComplexPower_finite [IsLocalRing R] [Algebra ℂ R]
    (hRange : 2 < 2 * g + n) :
    ∃ m : ℕ, ∀ d, m ≤ d → Module.Finite R (V F A d) := by
  obtain ⟨T, hT, b, hff, ρ, f, hfin, hf⟩ := actualStableFiniteProjectionAfterLocalCover F
  let : Algebra R T := (Spec.preimage b).hom.toAlgebra
  let : Module.FaithfullyFlat R T := hff
  let : Algebra ℚ T := ((algebraMap R T).comp
    ((algebraMap ℂ R).comp (algebraMap ℚ ℂ))).toAlgebra
  let : IsLocalRing T := hT
  let : IsFinite f := hfin
  let : IsProper (q F) := F.prestable.proper
  let G := cartesianStableFamily F b
  let D := actualStableLogarithmicFramesOfBaseChange F A b
  have H : IsPullback (pullback.fst (q F) b) (pullback.snd (q F) b)
      (q F) (Spec.algebraMap R T) := by
    rw [show Spec.algebraMap R T = b from Spec.map_preimage b]
    exact IsPullback.of_hasPullback _ _
  obtain ⟨m, hm⟩ := finiteOnProjection G D hRange f hf
  refine ⟨m, ?_⟩
  intro d hd
  let : (M F A d).IsLocallyFree := actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d
  let : Module.Finite T (((affineGroundModuleSheafFunctor
    (pullback.snd (q F) b)).obj (M G D d)).obj.obj (op ⊤)) := hm d hd
  let E := actualGroundPullbackTopSectionsTensorEquiv_of_flat H (M F A d) (M G D d)
    (actualStableLogarithmicFramedPower_baseChangeIso F A b d).hom
  let : Module.Finite T (T ⊗[R] V F A d) := Module.Finite.equiv E.symm
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat T

end WP.AlgebraicGeometry.MarkedCurves
