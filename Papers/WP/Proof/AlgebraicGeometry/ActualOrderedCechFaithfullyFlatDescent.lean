import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleCechBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! Positive exactness of the ordered Čech complex descends across the
actual faithfully flat scalar extension of the original scheme and sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TensorProduct
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] [Module.FaithfullyFlat R K]
  {X Y : Scheme.{0}} [X.IsSeparated]
  {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of K)} {f : Y ⟶ X}
  (H : IsPullback f p q (Spec.map (CommRingCat.ofHom (algebraMap R K)))) {m : ℕ}
  (U : Fin m → X.Opens)

private abbrev C (M : X.Modules) :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor q).obj M) U
private abbrev D (N : Y.Modules) :=
  actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor p).obj N)
    (fun i => f ⁻¹ᵁ U i)

include H

/-- Positive exactness of the actual changed Čech sections on inverse
images of a finite affine family of opens gives positive exactness originally. -/
theorem actualGroundOrderedCechPositiveExact_of_faithfullyFlat
    (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
    (e : (Scheme.Modules.pullback f).obj M ⟶ N) [IsIso e]
    (hAff : ∀ i, IsAffineOpen (U i))
    (hEx : actualOrderedCechPositiveExact (D (p := p) (f := f) U N)) :
    actualOrderedCechPositiveExact (C (q := q) U M) := by
  let L (j : ℕ) := actualGroundPullbackOrderedCechTensor q p f H.w M N e U j
  let C₀ := C (q := q) U M
  let D₀ := D (p := p) (f := f) U N
  let d (j : ℕ) := (C₀.d j (j + 1)).hom
  let d' (j : ℕ) := (D₀.d j (j + 1)).hom
  let δ (j : ℕ) := AlgebraTensorModule.lTensor K K (d j)
  have hBij (j : ℕ) : Function.Bijective (L j) := by
    apply actualGroundPullbackOrderedCechTensor_bijective
    intro t
    exact actualGroundPullbackSectionTensor_bijective_of_affine H M N e _
      (IsAffineOpen.iInf (fun i => hAff (t.val i)))
  let A (j : ℕ) := LinearEquiv.ofBijective (L j) (hBij j)
  have hCom (j : ℕ) : (d' j).comp (A j).toLinearMap = (A (j + 1)).toLinearMap.comp (δ j) := by
    ext x
    exact (actualGroundPullbackOrderedCechTensor_differential q p f H.w M N e U j x).symm
  intro j
  apply (Module.FaithfullyFlat.lTensor_exact_iff_exact R K (d j) (d (j + 1))).mp
  exact (Function.Exact.iff_of_ladder_linearEquiv (hCom j) (hCom (j + 1))).mp (hEx j)

section Power

variable {L : X.Modules}
  (F : ∀ i, L.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))

private abbrev u (i j : Fin m) : Γ(X, U i ⊓ U j) := actualOpenFrameTransition U F i j
private abbrev v := actualZariskiGluedLine_restrictTransition U (u U F) f
private abbrev M₀ (d : ℕ) := actualZariskiGluedLine U (fun i j => u U F i j ^ d)
private abbrev M₁ (d : ℕ) :=
  actualZariskiGluedLine (fun i => f ⁻¹ᵁ U i) (fun i j => v (f := f) U F i j ^ d)

/-- Positive vanishing on the actual faithfully flat extension of the
original powered frames descends to the original ordered Čech complex. -/
theorem actualRankOnePowerSections_orderedCech_positiveExact_of_faithfullyFlat
    (d : ℕ) (hU : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (hEx : actualOrderedCechPositiveExact (D (p := p) (f := f) U (M₁ (f := f) U F d))) :
    actualOrderedCechPositiveExact (C (q := q) U (M₀ U F d)) := by
  let : (M₀ U F d).IsLocallyFree := actualZariskiLinePower_locallyFree U F hU d
  exact actualGroundOrderedCechPositiveExact_of_faithfullyFlat H U (M₀ U F d)
    (M₁ (f := f) U F d) (actualZariskiLinePower_pullbackIso U F f hU d).hom hAff hEx

end Power

end WP.AlgebraicGeometry.MarkedCurves
