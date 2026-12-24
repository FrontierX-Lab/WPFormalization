import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCechCokernelBaseChange
import Mathlib.RingTheory.LocalRing.Module

/-! Native vanishing on the original finite relative line source from
vanishing on its actual closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1 TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R : Type} [Field K] [CommRing R] [IsLocalRing R]
    {ρ : Polynomial K →+* R} {X : Scheme.{0}} (f : X ⟶ Line K R ρ)

private abbrev q := f ≫ toBase K R ρ
private abbrev k := IsLocalRing.ResidueField R
private abbrev r := Spec.algebraMap R (k (R := R))
private abbrev U (i : Bool) := f ⁻¹ᵁ (polynomialChart K R ρ i).opensRange

set_option maxHeartbeats 1600000 in
-- Use the same original Laurent difference in Nakayama and in native H¹.
/-- The original framed line has zero native first cohomology if its
actual residue pullback does. -/
theorem actualFiniteRelativeProjectiveLine_framedModule_nativeH1_zero_of_residue
    [IsFinite f] (M : X.Modules) [M.IsQuasicoherent] {ι : Type} (O : ι → X.Opens)
    (G : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (hO : iSup O = ⊤) {Y : Scheme.{0}} {j : Y ⟶ X}
    {p : Y ⟶ Spec (CommRingCat.of (k (R := R)))}
    (H : IsPullback j p (q f) (r (R := R)))
    (N : Y.Modules) [N.IsQuasicoherent] (e : (Scheme.Modules.pullback j).obj M ⟶ N) [IsIso e]
    (hN : Subsingleton (actualNativeAffineModuleCohomology p N 1)) :
    Subsingleton (actualNativeAffineModuleCohomology (q f) M 1) := by
  have hCover : iSup (U f) = ⊤ := f.iSup_preimage_eq_top (twoChartCover K R ρ).iSup_opensRange
  have hAff (i : Bool) : IsAffineOpen (U f i) :=
    (isAffineOpen_opensRange (polynomialChart K R ρ i)).preimage f
  have hOverlap : IsAffineOpen (U f false ⊓ U f true) := by
    rw [← f.preimage_inf, ← laurentOverlap_range]
    exact (isAffineOpen_opensRange (laurentOverlap ρ)).preimage f
  let : Module.Finite R (actualNativeAffineModuleCohomology (q f) M 1) :=
    actualFiniteRelativeProjectiveLine_framedModule_nativeH1_finite f M O G hO
  let E := actualGroundPullbackTwoOpenNativeH1Equiv H M N e (U f) hCover hAff hOverlap
  have hZero : Subsingleton (k (R := R) ⊗[R] actualNativeAffineModuleCohomology (q f) M 1) :=
    E.toEquiv.subsingleton_congr.mpr hN
  exact (IsLocalRing.subsingleton_tensorProduct (R := R)).mp hZero

end WP.AlgebraicGeometry.MarkedCurves
