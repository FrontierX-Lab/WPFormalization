import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLinePencilSectionRingFiniteType
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableFramedSectionsFinite

/-! Finite generation of the original prestable section algebra from a
covering pencil and eventual native vanishing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℚ R]
    {g n : ℕ} (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
    {M : F.curve.Modules} {ι : Type} (O : ι → F.curve.Opens)
    (G : ∀ i, M.over (O i) ≅ SheafOfModules.unit (F.curve.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(F.curve, O i ⊓ O j) := actualOpenFrameTransition O G i j
private abbrev P (d : ℕ) := actualZariskiGluedLine O (fun i j => u F O G i j ^ d)

/-- The initial powers have finite modules of sections on the original
Noetherian local base. The covering pencil generates the higher powers. -/
theorem actualPrestableFramedSectionRing_finiteType_of_pencil (hO : iSup O = ⊤)
    {d : ℕ} (hd : 0 < d) (s t : actualZariskiLinePowerSections O (u F O G) d)
    (hCover : actualZariskiLinePowerSections_nonvanishing O (u F O G) s ⊔
      actualZariskiLinePowerSections_nonvanishing O (u F O G) t = ⊤)
    (m : ℕ) (hH1 : ∀ a, m ≤ a → Subsingleton
      (actualNativeAffineModuleCohomology F.projection (P F O G a) 1)) :
    Algebra.FiniteType R (actualAffineSectionRing F.projection O (u F O G)) := by
  let : HasExt (AdditiveSheaves F.curve) := structureHasExt F.curve
  refine actualAffineSectionRing_finiteType_of_pencil F.projection O (u F O G)
    (fun i j => (actualOpenFrameTransition O G i j).isUnit) hd s t hCover m ?_ ?_
  · intro a _
    exact actualPrestableFramedPower_globalSections_finite F O G hO a
  · intro a ha
    change Subsingleton (actualNativeAffineModuleCohomology F.projection (P F O G a) 1)
    exact hH1 a ha

end WP.AlgebraicGeometry.MarkedCurves
