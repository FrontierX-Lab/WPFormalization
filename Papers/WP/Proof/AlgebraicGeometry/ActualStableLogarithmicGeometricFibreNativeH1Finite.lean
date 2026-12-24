import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineLaurentDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedKernel
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedNativeH1Dual
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFiniteMapFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicFiniteFrameProj
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! Native first cohomology of every genuine stable logarithmic power on
an original geometric field fibre is finite over its own field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {genus n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) genus n)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev C := actualStableLogarithmicFiniteFrames F
private abbrev O (i : Fin (C F).size) : (X F).Opens := ((C F).opens i).val
private abbrev u (i j : Fin (C F).size) : Γ(X F, O F i ⊓ O F j) :=
  actualOpenFrameTransition (O F) (C F).frame i j

variable {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev Y := pullback (q F) y
private abbrev f := pullback.fst (q F) y
private abbrev p := pullback.snd (q F) y
private abbrev V (i : Fin (C F).size) := (f F y) ⁻¹ᵁ O F i

private abbrev t := actualZariskiGluedLine_restrictTransition (O F) (u F) (f F y)

/-- The genuine line power with the original stable logarithmic transitions
on the actual inverse-image cover of the geometric field fibre. -/
def actualStableLogarithmicGeometricFibrePower (d : ℕ) : (Y F y).Modules :=
  actualZariskiGluedLine (V F y) (fun i j => t F y i j ^ d)

/-- The fibre power is the actual sheaf pullback of the original logarithmic power. -/
def actualStableLogarithmicGeometricFibrePower_pullbackIso (d : ℕ) :
    (Scheme.Modules.pullback (f F y)).obj
      (actualZariskiGluedLine (O F) (fun i j => u F i j ^ d)) ≅
        actualStableLogarithmicGeometricFibrePower F y d :=
  actualZariskiLinePower_pullbackIso (O F) (C F).frame (f F y) (C F).covers d

private abbrev L :=
  (Scheme.Modules.pullback (f F y)).obj (actualStableCanonicalLogarithmicLine F)

private def G (i : Fin (C F).size) :
    (L F y).over (V F y i) ≅ SheafOfModules.unit ((Y F y).ringCatSheaf.over (V F y i)) :=
  actualRankOneFrame_pullback (O F) (C F).frame (f F y) (Iso.refl _) (C F).covers i

private theorem cover : iSup (V F y) = ⊤ := by
  change (⨆ i, (f F y) ⁻¹ᵁ O F i) = ⊤
  rw [← (f F y).preimage_iSup, (C F).covers, (f F y).preimage_top]

private theorem compareTransition :
    (fun i j : Fin (C F).size =>
      (actualOpenFrameTransition (V F y) (G F y) i j : Γ(Y F y, V F y i ⊓ V F y j))) =
      t F y :=
  actualRankOneFrame_pullback_transition (O F) (C F).frame (f F y)
    (Iso.refl _) (C F).covers

private abbrev res {Z : Scheme.{0}} {A B : Z.Opens} (h : B ≤ A) :
    Γ(Z, A) →+* Γ(Z, B) := (Z.presheaf.map (homOfLE h).op).hom

private theorem powerDiag (d : ℕ) (i : Fin (C F).size) :
    res (show V F y i ≤ V F y i ⊓ V F y i from le_inf le_rfl le_rfl) (t F y i i ^ d) = 1 := by
  rw [← compareTransition F y, map_pow, actualOpenFrameTransition_diagonal, one_pow]

private theorem powerCocycle (d : ℕ) (i j k : Fin (C F).size) :
    let D := V F y i ⊓ (V F y j ⊓ V F y k)
    res (show D ≤ V F y i ⊓ V F y j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (t F y i j ^ d) *
      res (show D ≤ V F y j ⊓ V F y k from inf_le_right) (t F y j k ^ d) =
      res (show D ≤ V F y i ⊓ V F y k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (t F y i k ^ d) := by
  let D := V F y i ⊓ (V F y j ⊓ V F y k)
  let hi : D ≤ V F y i := inf_le_left
  let hj : D ≤ V F y j := inf_le_right.trans inf_le_left
  let hk : D ≤ V F y k := inf_le_right.trans inf_le_right
  change res (le_inf hi hj) (t F y i j ^ d) * res (le_inf hj hk) (t F y j k ^ d) =
    res (le_inf hi hk) (t F y i k ^ d)
  rw [← compareTransition F y, map_pow, map_pow, map_pow, ← mul_pow,
    actualOpenFrameTransition_cocycle (V F y) (G F y) i j k hi hj hk]

private def powerFrame (d : ℕ) (i : Fin (C F).size) :
    (actualStableLogarithmicGeometricFibrePower F y d).over (V F y i) ≅
      SheafOfModules.unit ((Y F y).ringCatSheaf.over (V F y i)) :=
  actualZariskiGluedLine_overFrame (V F y) (fun j k => t F y j k ^ d)
    (powerDiag F y d) (powerCocycle F y d) i

set_option maxHeartbeats 1800000 in
-- Keep the original geometric fibre, its true field, and the inherited logarithmic transitions.
/-- Every nonnegative power of the genuine original stable logarithmic line
has finite native H¹ on every actual geometric field fibre. -/
theorem actualStableLogarithmicGeometricFibrePower_nativeH1_finite [IsAlgClosed K] (d : ℕ) :
    Module.Finite K
      (actualNativeAffineModuleCohomology (p F y) (actualStableLogarithmicGeometricFibrePower F y d)
        1) := by
  let : GeometricallyReduced (q F) := F.prestable.reduced
  let : IsReduced (Y F y) :=
    GeometricallyReduced.geometrically_isReduced y (f F y) (p F y) (.of_hasPullback (q F) y)
  let N := actualStableLogarithmicGeometricFibrePower F y d
  let : N.IsLocallyFree := actualZariskiGluedLine_locallyFree (V F y) (fun i j => t F y i j ^ d)
    (powerDiag F y d) (powerCocycle F y d) (cover F y)
  let : N.IsQuasicoherent := inferInstance
  exact actualNodalCurve_framedModule_nativeH1_finite (p F y) (F.prestable.geometricFibres K y)
    N (V F y) (powerFrame F y d) (cover F y)

/-- Degree-one homology of the original finite affine frames on the geometric
fibre is the native cohomology of that same logarithmic power. -/
def actualStableLogarithmicGeometricFibrePower_orderedCechH1EquivNative (d : ℕ) :
    (actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (p F y)).obj
        (actualStableLogarithmicGeometricFibrePower F y d)) (V F y)).homology 1
      ≃ₗ[K] actualNativeAffineModuleCohomology (p F y)
        (actualStableLogarithmicGeometricFibrePower F y d) 1 := by
  let N := actualStableLogarithmicGeometricFibrePower F y d
  let : N.IsLocallyFree := actualZariskiGluedLine_locallyFree (V F y) (fun i j => t F y i j ^ d)
    (powerDiag F y d) (powerCocycle F y d) (cover F y)
  let : N.IsQuasicoherent := inferInstance
  let : IsAffineHom (f F y) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (q F) y).flip inferInstance
  have hAffine (i : Fin (C F).size) : IsAffineOpen (V F y i) :=
    ((C F).opens i).property.preimage (f F y)
  exact actualFiniteOrderedCechHomologyOneEquivOpenCover
    ((affineGroundModuleSheafFunctor (p F y)).obj N) (V F y) ≪≫ₗ
      actualAffineModuleCechH1LinearEquivNative (p F y) N (V F y) hAffine (cover F y)

/-- Degree-one homology of the original finite logarithmic frame Čech complex
is finite over the field of the actual geometric fibre. -/
theorem actualStableLogarithmicGeometricFibrePower_orderedCechH1_finite [IsAlgClosed K] (d : ℕ) :
    Module.Finite K ((actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (p F y)).obj
        (actualStableLogarithmicGeometricFibrePower F y d)) (V F y)).homology 1) := by
  let : Module.Finite K (actualNativeAffineModuleCohomology (p F y)
      (actualStableLogarithmicGeometricFibrePower F y d) 1) :=
    actualStableLogarithmicGeometricFibrePower_nativeH1_finite F y d
  exact Module.Finite.of_surjective
    (actualStableLogarithmicGeometricFibrePower_orderedCechH1EquivNative F y d).symm.toLinearMap
    (actualStableLogarithmicGeometricFibrePower_orderedCechH1EquivNative F y d).symm.surjective

set_option maxHeartbeats 1800000 in
-- Keep the original fibre field and the actual power of the inherited logarithmic line.
/-- Global sections of every nonnegative power of the actual stable
logarithmic line are finite over their original geometric fibre field. -/
theorem actualStableLogarithmicGeometricFibrePower_globalSections_finite
    [IsAlgClosed K] (d : ℕ) :
    Module.Finite K (((affineGroundModuleSheafFunctor (p F y)).obj
      (actualStableLogarithmicGeometricFibrePower F y d)).obj.obj (op ⊤)) := by
  let : GeometricallyReduced (q F) := F.prestable.reduced
  let : IsReduced (Y F y) :=
    GeometricallyReduced.geometrically_isReduced y (f F y) (p F y) (.of_hasPullback (q F) y)
  let N := actualStableLogarithmicGeometricFibrePower F y d
  let : N.IsLocallyFree := actualZariskiGluedLine_locallyFree (V F y) (fun i j => t F y i j ^ d)
    (powerDiag F y d) (powerCocycle F y d) (cover F y)
  let : N.IsQuasicoherent := inferInstance
  obtain ⟨a, ha, hfin, hflat⟩ := exists_actualNodalCurve_finiteFlatProjectiveLineMap
    (p F y) (F.prestable.geometricFibres K y)
  let : IsFinite a := hfin
  let : Flat a := hflat
  exact ha ▸ actualFiniteFlatProjectiveLine_framedModule_globalSections_finite
    a N (V F y) (powerFrame F y d) (cover F y)

set_option maxHeartbeats 1800000 in
-- Use the genuine finite flat projection of the original fibre with its actual inherited line.
/-- The ground dual of native H¹ of every actual geometric logarithmic power
is computed by a finite Laurent residue annihilator of its genuine two opens. -/
theorem actualStableLogarithmicGeometricFibrePower_nativeH1ResidueDual
    [IsAlgClosed K] (d : ℕ) :
    ∃ (n : ℕ) (g : (Fin n →₀ LaurentPolynomial K) ≃ₗ[LaurentPolynomial K]
        (Fin n →₀ LaurentPolynomial K)),
      Nonempty (actualLaurentCechResidueAnnihilator (actualFreeLaurentTransitionInCoefficients g)
        ≃ₗ[K] (actualNativeAffineModuleCohomology (p F y)
          (actualStableLogarithmicGeometricFibrePower F y d) 1 →ₗ[K] K)) := by
  let : GeometricallyReduced (q F) := F.prestable.reduced
  let : IsReduced (Y F y) :=
    GeometricallyReduced.geometrically_isReduced y (f F y) (p F y) (.of_hasPullback (q F) y)
  let N := actualStableLogarithmicGeometricFibrePower F y d
  let : N.IsLocallyFree := actualZariskiGluedLine_locallyFree (V F y) (fun i j => t F y i j ^ d)
    (powerDiag F y d) (powerCocycle F y d) (cover F y)
  let : N.IsQuasicoherent := inferInstance
  obtain ⟨a, ha, hfin, hflat⟩ := exists_actualNodalCurve_finiteFlatProjectiveLineMap
    (p F y) (F.prestable.geometricFibres K y)
  let : IsFinite a := hfin
  let : Flat a := hflat
  exact ha ▸ actualFiniteFlatProjectiveLine_framedModule_nativeH1ResidueDual
    a N (V F y) (powerFrame F y d) (cover F y)

end WP.AlgebraicGeometry.MarkedCurves
