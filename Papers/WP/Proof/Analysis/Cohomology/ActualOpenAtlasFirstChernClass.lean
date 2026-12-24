import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasLineCurvature
import Mathlib.LinearAlgebra.Span.Basic

/-! The normalized curvature defines a class in the homology of the same
arrow-invariant real de Rham complex, independent of the connection. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace WP.Geometry.Cohomology.OpenComplexLineConnection

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : OpenSmoothChartArrows ι A E} {L : OpenComplexLineFrames C}

private theorem differential_one : C.deRham.d 1 2 = ModuleCat.ofHom (C.differential 1) := by
  exact CochainComplex.of_d (fun n => ModuleCat.of ℝ (C.forms n))
    (fun n => ModuleCat.ofHom (C.differential n)) 1

private theorem differential_two : C.deRham.d 2 3 = ModuleCat.ofHom (C.differential 2) := by
  exact CochainComplex.of_d (fun n => ModuleCat.of ℝ (C.forms n))
    (fun n => ModuleCat.ofHom (C.differential n)) 2

private def curvatureGenerator (D : OpenComplexLineConnection C L) :
    ModuleCat.of ℝ ℝ ⟶ C.deRham.X 2 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ D.curvature)

private theorem curvatureGenerator_closed (D : OpenComplexLineConnection C L) :
    D.curvatureGenerator ≫ C.deRham.d 2 3 = 0 := by
  rw [differential_two]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change C.differential 2 (s • D.curvature) = 0
  rw [map_smul, D.differential_curvature, smul_zero]

private def curvatureCycles (D : OpenComplexLineConnection C L) :
    ModuleCat.of ℝ ℝ ⟶ C.deRham.cycles 2 :=
  C.deRham.liftCycles' D.curvatureGenerator 3 (ComplexShape.up_mk 2 3 rfl)
    D.curvatureGenerator_closed

/-- The first Chern class represented by the normalized real curvature. -/
def firstChernClass (D : OpenComplexLineConnection C L) : C.cohomology 2 :=
  (D.curvatureCycles ≫ C.deRham.homologyπ 2) 1

/-- Two smooth connections with the same frame changes give the same class in
the actual real de Rham cohomology. -/
theorem firstChernClass_eq (D D' : OpenComplexLineConnection C L) :
    D.firstChernClass = D'.firstChernClass := by
  let primitive : ModuleCat.of ℝ ℝ ⟶ C.deRham.X 1 :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ (D.differenceForm D'))
  have hCycles : D.curvatureCycles - D'.curvatureCycles = primitive ≫ C.deRham.toCycles 1 2 := by
    apply (cancel_mono (C.deRham.iCycles 2)).mp
    simp only [Preadditive.sub_comp, Category.assoc, HomologicalComplex.toCycles_i,
      curvatureCycles, HomologicalComplex.liftCycles_i, differential_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change s • D.curvature - s • D'.curvature = C.differential 1 (s • D.differenceForm D')
    rw [map_smul, D.differential_differenceForm, smul_sub]
  have hClass : D.curvatureCycles ≫ C.deRham.homologyπ 2 =
      D'.curvatureCycles ≫ C.deRham.homologyπ 2 := by
    apply sub_eq_zero.mp
    rw [← Preadditive.sub_comp, hCycles, Category.assoc,
      HomologicalComplex.toCycles_comp_homologyπ, Limits.comp_zero]
  exact congrArg (fun f : ModuleCat.of ℝ ℝ ⟶ C.cohomology 2 => f 1) hClass

end WP.Geometry.Cohomology.OpenComplexLineConnection
