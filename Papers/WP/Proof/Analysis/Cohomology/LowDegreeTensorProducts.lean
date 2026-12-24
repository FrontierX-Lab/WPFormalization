import Papers.WP.Proof.Analysis.Cohomology.GlobalTwoCohomology
import Mathlib.LinearAlgebra.Determinant

/-! Genuine low-degree tensor products on the actual real tangent model ℂ.
The degree-one product is the ordinary alternating exterior product; its mixed
term is retained, and dimension truncation is handled separately. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open SmoothForms ProjectiveDeRham ContinuousAlternatingMap

def zeroValue (a : ℂ [⋀^Fin 0]→L[ℝ] ℂ) : ℂ := a Fin.elim0

def oneAsLinear (a : ℂ [⋀^Fin 1]→L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).symm a

@[simp] theorem oneAsLinear_apply (a : ℂ [⋀^Fin 1]→L[ℝ] ℂ) (v : ℂ) :
    oneAsLinear a v = a (fun _ => v) := rfl

/-- The genuine complex-valued exterior product of two real one-forms. -/
def oneWedge (a b : ℂ [⋀^Fin 1]→L[ℝ] ℂ) : ℂ [⋀^Fin 2]→L[ℝ] ℂ :=
  alternatizeUncurryFin (((ContinuousLinearMap.lsmul ℝ ℂ).flip b).comp (oneAsLinear a))

theorem oneWedge_apply (a b : ℂ [⋀^Fin 1]→L[ℝ] ℂ) (v : Fin 2 → ℂ) :
    oneWedge a b v = a (fun _ => v 0) * b (fun _ => v 1) -
      a (fun _ => v 1) * b (fun _ => v 0) := by
  rw [oneWedge, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth v = (fun _ => v 1) := by
    funext k
    fin_cases k
    rfl
  have h1 : (1 : Fin 2).removeNth v = (fun _ => v 0) := by
    funext k
    fin_cases k
    rfl
  rw [h0, h1]
  simp [sub_eq_add_neg, ContinuousLinearMap.lsmul_apply]

theorem oneWedge_pullback (a b : ℂ [⋀^Fin 1]→L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ) :
    (oneWedge a b).compContinuousLinearMap L =
      oneWedge (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  ext v
  simp only [compContinuousLinearMap_apply, oneWedge_apply, Function.comp_def]

theorem oneWedge_anticomm (a b : ℂ [⋀^Fin 1]→L[ℝ] ℂ) : oneWedge a b = -oneWedge b a := by
  ext v
  simp only [oneWedge_apply, ContinuousAlternatingMap.neg_apply]
  ring

theorem oneWedge_add_left (a b c : ℂ [⋀^Fin 1]→L[ℝ] ℂ) :
    oneWedge (a + b) c = oneWedge a c + oneWedge b c := by
  ext v
  simp only [oneWedge_apply, ContinuousAlternatingMap.add_apply]
  ring

theorem oneWedge_add_right (a b c : ℂ [⋀^Fin 1]→L[ℝ] ℂ) :
    oneWedge a (b + c) = oneWedge a b + oneWedge a c := by
  ext v
  simp only [oneWedge_apply, ContinuousAlternatingMap.add_apply]
  ring

theorem oneWedge_smul_left (c : ℂ) (a b : ℂ [⋀^Fin 1]→L[ℝ] ℂ) :
    oneWedge (c • a) b = c • oneWedge a b := by
  ext v
  simp only [oneWedge_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

theorem oneWedge_smul_right (c : ℂ) (a b : ℂ [⋀^Fin 1]→L[ℝ] ℂ) :
    oneWedge a (c • b) = c • oneWedge a b := by
  ext v
  simp only [oneWedge_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- A two-form is determined by its value on the genuine oriented real basis. -/
theorem twoForm_ext_basis (a b : ℂ [⋀^Fin 2]→L[ℝ] ℂ)
    (h : a ![1, Complex.I] = b ![1, Complex.I]) : a = b := by
  have hr : Complex.reLm.compAlternatingMap a.toAlternatingMap =
      Complex.reLm.compAlternatingMap b.toAlternatingMap := by
    rw [(Complex.reLm.compAlternatingMap a.toAlternatingMap).eq_smul_basis_det Complex.basisOneI,
      (Complex.reLm.compAlternatingMap b.toAlternatingMap).eq_smul_basis_det Complex.basisOneI]
    congr 1
    change (a Complex.basisOneI).re = (b Complex.basisOneI).re
    simpa only [Complex.coe_basisOneI] using congrArg Complex.re h
  have hi : Complex.imLm.compAlternatingMap a.toAlternatingMap =
      Complex.imLm.compAlternatingMap b.toAlternatingMap := by
    rw [(Complex.imLm.compAlternatingMap a.toAlternatingMap).eq_smul_basis_det Complex.basisOneI,
      (Complex.imLm.compAlternatingMap b.toAlternatingMap).eq_smul_basis_det Complex.basisOneI]
    congr 1
    change (a Complex.basisOneI).im = (b Complex.basisOneI).im
    simpa only [Complex.coe_basisOneI] using congrArg Complex.im h
  ext v
  exact Complex.ext (congrArg (fun f : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ => f v) hr)
    (congrArg (fun f : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ => f v) hi)

def realCoordinateForm : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (Complex.ofRealCLM.comp Complex.reCLM)

def imagCoordinateForm : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (Complex.ofRealCLM.comp Complex.imCLM)

def planeAreaForm : ℂ [⋀^Fin 2]→L[ℝ] ℂ := oneWedge realCoordinateForm imagCoordinateForm

@[simp] theorem planeAreaForm_basis : planeAreaForm ![1, Complex.I] = 1 := by
  simp [planeAreaForm, oneWedge_apply, realCoordinateForm, imagCoordinateForm]

theorem twoForm_eq_basis_smul (a : ℂ [⋀^Fin 2]→L[ℝ] ℂ) :
    a = a ![1, Complex.I] • planeAreaForm := by
  apply twoForm_ext_basis
  simp

end WP.Geometry.ProjectiveWedge
