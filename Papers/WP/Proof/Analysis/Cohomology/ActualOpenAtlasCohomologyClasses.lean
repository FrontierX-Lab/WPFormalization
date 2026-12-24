import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasDeRham
import Mathlib.LinearAlgebra.Span.Basic

/-! The linear map taking a closed open-atlas form to its class, and the
annihilation of genuine exact forms in the same real de Rham cohomology. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (C : OpenSmoothChartArrows ι A E)

abbrev closedForms (n : ℕ) := LinearMap.ker (C.differential n)

private theorem deRham_d (n : ℕ) : C.deRham.d n (n + 1) = ModuleCat.ofHom (C.differential n) :=
  CochainComplex.of_d (fun k => ModuleCat.of ℝ (C.forms k))
    (fun k => ModuleCat.ofHom (C.differential k)) n

private def closedToCycles (n : ℕ) :
    ModuleCat.of ℝ (C.closedForms n) ⟶ C.deRham.cycles n := by
  refine C.deRham.liftCycles' (ModuleCat.ofHom (C.closedForms n).subtype) (n + 1)
    (ComplexShape.up_mk n (n + 1) rfl) ?_
  rw [C.deRham_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact z.property

private theorem closedToCycles_i (n : ℕ) :
    C.closedToCycles n ≫ C.deRham.iCycles n = ModuleCat.ofHom (C.closedForms n).subtype := by
  unfold closedToCycles
  exact HomologicalComplex.liftCycles_i _ _ _ _ _

/-- Passage from a compatible closed form to a cohomology class is real linear. -/
def closedFormClass (n : ℕ) : C.closedForms n →ₗ[ℝ] C.cohomology n :=
  (C.closedToCycles n ≫ C.deRham.homologyπ n).hom

private def formGenerator {n : ℕ} (z : C.closedForms n) : ModuleCat.of ℝ ℝ ⟶ C.deRham.X n :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ z.val)

private theorem formGenerator_closed {n : ℕ} (z : C.closedForms n) :
    C.formGenerator z ≫ C.deRham.d n (n + 1) = 0 := by
  rw [C.deRham_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change C.differential n (s • z.val) = 0
  rw [map_smul, z.property, smul_zero]

/-- Evaluation at one of the class map for a single closed generator agrees
with the linear class map on all compatible closed forms. -/
theorem closedFormClass_eq_generator {n : ℕ} (z : C.closedForms n) :
    C.closedFormClass n z =
      (C.deRham.liftCycles' (C.formGenerator z) (n + 1) (ComplexShape.up_mk n (n + 1) rfl)
        (C.formGenerator_closed z) ≫ C.deRham.homologyπ n) 1 := by
  let line : ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ (C.closedForms n) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℝ _ z)
  have hMap : line ≫ C.closedToCycles n =
      C.deRham.liftCycles' (C.formGenerator z) (n + 1) (ComplexShape.up_mk n (n + 1) rfl)
        (C.formGenerator_closed z) := by
    have hGen :
        C.deRham.liftCycles' (C.formGenerator z) (n + 1) (ComplexShape.up_mk n (n + 1) rfl)
          (C.formGenerator_closed z) ≫ C.deRham.iCycles n = C.formGenerator z :=
      HomologicalComplex.liftCycles_i _ _ _ _ _
    apply (cancel_mono (C.deRham.iCycles n)).mp
    rw [Category.assoc, C.closedToCycles_i, hGen]
    rfl
  have hOne : line 1 = z := LinearMap.toSpanSingleton_apply_one _ _ _
  have hClass : line ≫ (C.closedToCycles n ≫ C.deRham.homologyπ n) =
      C.deRham.liftCycles' (C.formGenerator z) (n + 1) (ComplexShape.up_mk n (n + 1) rfl)
        (C.formGenerator_closed z) ≫ C.deRham.homologyπ n := by
    rw [← Category.assoc, hMap]
  have hEval := congrArg (fun f : ModuleCat.of ℝ ℝ ⟶ C.cohomology n => f.hom 1) hClass
  change C.closedFormClass n (line.hom 1) = _ at hEval
  change line.hom 1 = z at hOne
  rw [hOne] at hEval
  exact hEval

/-- The actual differential as a linear map into closed forms in the next degree. -/
def boundaryInClosed (n : ℕ) : C.forms n →ₗ[ℝ] C.closedForms (n + 1) :=
  (C.differential n).codRestrict (C.closedForms (n + 1)) fun form =>
    DFunLike.congr_fun (C.differential_comp_eq_zero n) form

/-- A compatible exact form represents zero in the actual cohomology. -/
theorem closedFormClass_exact (n : ℕ) (form : C.forms n) :
    C.closedFormClass (n + 1)
      ⟨C.differential n form, DFunLike.congr_fun (C.differential_comp_eq_zero n) form⟩ = 0 := by
  let K := C.deRham
  let f : K.X n ⟶ ModuleCat.of ℝ (C.closedForms (n + 1)) :=
    ModuleCat.ofHom (C.boundaryInClosed n)
  let incl : ModuleCat.of ℝ (C.closedForms (n + 1)) ⟶ K.X (n + 1) :=
    ModuleCat.ofHom (C.closedForms (n + 1)).subtype
  have hIncl : C.closedToCycles (n + 1) ≫ K.iCycles (n + 1) = incl :=
    C.closedToCycles_i (n + 1)
  have hCycles : f ≫ C.closedToCycles (n + 1) = K.toCycles n (n + 1) := by
    apply (cancel_mono (K.iCycles (n + 1))).mp
    calc
      (f ≫ C.closedToCycles (n + 1)) ≫ K.iCycles (n + 1) =
          f ≫ (C.closedToCycles (n + 1) ≫ K.iCycles (n + 1)) := Category.assoc _ _ _
      _ = f ≫ incl := congrArg (fun a => f ≫ a) hIncl
      _ = K.d n (n + 1) := (C.deRham_d n).symm
      _ = K.toCycles n (n + 1) ≫ K.iCycles (n + 1) :=
        (HomologicalComplex.toCycles_i (K := K) (i := n) (j := n + 1)).symm
  have hZero : f ≫ (C.closedToCycles (n + 1) ≫ K.homologyπ (n + 1)) = 0 := by
    calc
      _ = (f ≫ C.closedToCycles (n + 1)) ≫ K.homologyπ (n + 1) := (Category.assoc _ _ _).symm
      _ = K.toCycles n (n + 1) ≫ K.homologyπ (n + 1) :=
        congrArg (fun a : K.X n ⟶ K.cycles (n + 1) => a ≫ K.homologyπ (n + 1)) hCycles
      _ = 0 := HomologicalComplex.toCycles_comp_homologyπ (K := K) n (n + 1)
  exact congrArg (fun a : K.X n ⟶ C.cohomology (n + 1) => a form) hZero

private theorem d_comp_integral (n : ℕ) (I : C.forms (n + 1) →ₗ[ℝ] ℝ)
    (hStokes : ∀ α, I (C.differential n α) = 0) :
    C.deRham.d n (n + 1) ≫ ModuleCat.ofHom I = 0 := by
  rw [C.deRham_d]
  apply ModuleCat.hom_ext
  exact LinearMap.ext hStokes

private def integralOpcycles (n : ℕ) (I : C.forms (n + 1) →ₗ[ℝ] ℝ)
    (hStokes : ∀ α, I (C.differential n α) = 0) :
    C.deRham.opcycles (n + 1) ⟶ ModuleCat.of ℝ ℝ :=
  C.deRham.descOpcycles' (ModuleCat.ofHom I) n (ComplexShape.up_mk n (n + 1) rfl)
    (C.d_comp_integral n I hStokes)

/-- A chart integral that annihilates actual exterior derivatives descends
to the cohomology of the original compatible complex. -/
def cohomologyIntegral (n : ℕ) (I : C.forms (n + 1) →ₗ[ℝ] ℝ)
    (hStokes : ∀ α, I (C.differential n α) = 0) : C.cohomology (n + 1) →ₗ[ℝ] ℝ :=
  (C.deRham.homologyι (n + 1) ≫ C.integralOpcycles n I hStokes).hom

/-- The integrated class of a closed form has the integral of the original form. -/
theorem cohomologyIntegral_closedFormClass (n : ℕ) (I : C.forms (n + 1) →ₗ[ℝ] ℝ)
    (hStokes : ∀ α, I (C.differential n α) = 0) (α : C.closedForms (n + 1)) :
    C.cohomologyIntegral n I hStokes (C.closedFormClass (n + 1) α) = I α.val := by
  let readout : C.deRham.X (n + 1) ⟶ ModuleCat.of ℝ ℝ := ModuleCat.ofHom I
  let incl : ModuleCat.of ℝ (C.closedForms (n + 1)) ⟶ C.deRham.X (n + 1) :=
    ModuleCat.ofHom (C.closedForms (n + 1)).subtype
  have hIncl : C.closedToCycles (n + 1) ≫ C.deRham.iCycles (n + 1) = incl :=
    C.closedToCycles_i (n + 1)
  have hDesc : C.deRham.pOpcycles (n + 1) ≫ C.integralOpcycles n I hStokes = readout := by
    unfold integralOpcycles
    exact HomologicalComplex.p_descOpcycles _ _ _ _ _
  have hMap : (C.closedToCycles (n + 1) ≫ C.deRham.homologyπ (n + 1)) ≫
      (C.deRham.homologyι (n + 1) ≫ C.integralOpcycles n I hStokes) =
        ModuleCat.ofHom (I.comp (C.closedForms (n + 1)).subtype) := by
    calc
      _ = C.closedToCycles (n + 1) ≫ C.deRham.iCycles (n + 1) ≫ readout := by
        rw [Category.assoc, HomologicalComplex.homology_π_ι_assoc, hDesc]
      _ = (C.closedToCycles (n + 1) ≫ C.deRham.iCycles (n + 1)) ≫ readout :=
        (Category.assoc _ _ _).symm
      _ = incl ≫ readout := by rw [hIncl]
      _ = _ := rfl
  exact congrArg
    (fun f : ModuleCat.of ℝ (C.closedForms (n + 1)) ⟶ ModuleCat.of ℝ ℝ => f α) hMap

end WP.Geometry.Cohomology.OpenSmoothChartArrows
