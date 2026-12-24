import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteRelativeProjectiveLineLaurentDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenOrderedCechPerfectModel

/-! The true ordered Čech complex for the two original affine inverse
images of a finite flat relative projective line map is perfect. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K R : Type} [Field K] [CommRing R] {ρ : Polynomial K →+* R} {Y : Scheme.{0}}

private abbrev U (f : Y ⟶ Line K R ρ) (i : Bool) :=
  f ⁻¹ᵁ (polynomialChart K R ρ i).opensRange

private abbrev G (f : Y ⟶ Line K R ρ) (M : Y.Modules) :=
  (affineGroundModuleSheafFunctor (f ≫ toBase K R ρ)).obj M

/-- The original ordered Čech complex of the genuine two polynomial
inverse-image opens, with its actual ground module. -/
def actualFiniteRelativeLineOrderedCech (f : Y ⟶ Line K R ρ) (M : Y.Modules) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  actualFiniteOrderedCechComplex (G f M) (actualTwoOpenOrderedCover (U f))

/-- The actual finite flat relative projection of a framed original
line gives a bounded finite projective comparison for its real ordered
Čech complex over the original noetherian ground. -/
theorem actualFiniteFlatRelativeLine_exists_framedModuleOrderedCechModel
    [IsNoetherianRing R] (f : Y ⟶ Line K R ρ) [IsFinite f] [Flat f]
    (M : Y.Modules) [M.IsQuasicoherent] {ι : Type} (V : ι → Y.Opens)
    (F : ∀ i, M.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
    (hV : iSup V = ⊤) :
    ∃ (P : CochainComplex (ModuleCat.{0} R) ℤ)
      (model : P ⟶ (actualFiniteRelativeLineOrderedCech f M).extend ComplexShape.embeddingUpNat),
      QuasiIso model ∧ (∀ n : ℤ, 2 ≤ n → Subsingleton (P.X n)) ∧
      (∀ n, Module.Finite R (P.X n)) ∧ (∀ n, Module.Projective R (P.X n)) := by
  obtain ⟨_, A, B, d, e₀, e₁, hAf, hAp, hBf, hBp, he⟩ :=
    actualFiniteFlatRelativeProjectiveLine_framedModule_twoOpenDifference_finiteProjectiveModel
      f M V F hV
  let : Module.Finite R A := hAf
  let : Module.Projective R A := hAp
  let : Module.Finite R B := hBf
  let : Module.Projective R B := hBp
  exact actualTwoOpenOrderedCech_exists_finiteProjectiveModel (G f M) (U f) d e₀ e₁ he

end WP.AlgebraicGeometry.ProjectiveH1
