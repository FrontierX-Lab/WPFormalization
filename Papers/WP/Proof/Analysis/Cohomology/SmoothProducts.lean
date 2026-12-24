import Papers.WP.Proof.Analysis.Cohomology.LowDegreeTensorProducts

/-! Smooth scalar-form multiplication in every degree and the genuine product
of two smooth one-forms, descended to the actual projective atlas. -/
noncomputable section
namespace WP.Geometry.ProjectiveWedge
open SmoothForms ProjectiveDeRham ProjectiveNodal
open scoped ContDiff

theorem zeroValue_pullback (a : ℂ [⋀^Fin 0]→L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ) :
    zeroValue (a.compContinuousLinearMap L) = zeroValue a := by
  unfold zeroValue
  change a (L ∘ Fin.elim0) = a Fin.elim0
  congr 1
  funext i
  exact Fin.elim0 i

def scalarCoefficient (f : smoothForms ℂ ℂ 0) (z : ℂ) : ℂ := zeroValue (f.val z)

theorem scalarCoefficient_smooth (f : smoothForms ℂ ℂ 0) :
    ContDiff ℝ ∞ (scalarCoefficient f) :=
  (ContinuousAlternatingMap.apply ℝ ℂ ℂ (Fin.elim0 : Fin 0 → ℂ)).contDiff (n := ∞) |>.comp
    (smooth ℂ ℂ f)

/-- Actual pointwise multiplication of a form by a smooth complex function. -/
def localScalarProduct {n : ℕ} (f : smoothForms ℂ ℂ 0) (a : smoothForms ℂ ℂ n) :
    smoothForms ℂ ℂ n :=
  ⟨fun z => scalarCoefficient f z • a.val z, (scalarCoefficient_smooth f).smul (smooth ℂ ℂ a)⟩

theorem oneCoefficient_smooth (a : smoothForms ℂ ℂ 1) (v : ℂ) :
    ContDiff ℝ ∞ (fun z => a.val z (fun _ => v)) :=
  (ContinuousAlternatingMap.apply ℝ ℂ ℂ (fun _ : Fin 1 => v)).contDiff (n := ∞) |>.comp
    (smooth ℂ ℂ a)

theorem oneWedge_smooth (a b : smoothForms ℂ ℂ 1) :
    ContDiff ℝ ∞ (fun z => oneWedge (a.val z) (b.val z)) := by
  have hc := ((oneCoefficient_smooth a 1).mul (oneCoefficient_smooth b Complex.I)).sub
    ((oneCoefficient_smooth a Complex.I).mul (oneCoefficient_smooth b 1))
  have hh := hc.smul (contDiff_const (c := planeAreaForm))
  convert hh using 1
  funext z
  rw [twoForm_eq_basis_smul (oneWedge (a.val z) (b.val z)), oneWedge_apply]
  rfl

def localOneWedge (a b : smoothForms ℂ ℂ 1) : smoothForms ℂ ℂ 2 :=
  ⟨fun z => oneWedge (a.val z) (b.val z), oneWedge_smooth a b⟩

/-- Global scalar-form multiplication, preserving the genuine chart gluing. -/
def scalarProduct {n : ℕ} (f : atlasForms 0) (a : atlasForms n) : atlasForms n := by
  refine ⟨fun i => localScalarProduct (f.val i) (a.val i), ?_⟩
  intro i j z hz
  have hf := congrArg zeroValue (compatible f i j z hz)
  simp only [transitionPullback, zeroValue_pullback] at hf
  have ha := compatible a i j z hz
  change zeroValue ((f.val i).val z) • (a.val i).val z =
    (zeroValue ((f.val j).val (lineTransition i j z)) •
      (a.val j).val (lineTransition i j z)).compContinuousLinearMap
        (fderiv ℝ (lineTransition i j) z)
  rw [hf, ha]
  ext v
  rfl

/-- The actual global exterior product in degrees `(1,1)`. -/
def wedgeOne (a b : atlasForms 1) : atlasForms 2 := by
  refine ⟨fun i => localOneWedge (a.val i) (b.val i), ?_⟩
  intro i j z hz
  change oneWedge ((a.val i).val z) ((b.val i).val z) =
    (oneWedge ((a.val j).val (lineTransition i j z))
      ((b.val j).val (lineTransition i j z))).compContinuousLinearMap
        (fderiv ℝ (lineTransition i j) z)
  rw [compatible a i j z hz, compatible b i j z hz, oneWedge_pullback]
  rfl

theorem wedgeOne_apply (a b : atlasForms 1) (i : Bool) (z : ℂ) (v : Fin 2 → ℂ) :
    ((wedgeOne a b).val i).val z v =
      (a.val i).val z (fun _ => v 0) * (b.val i).val z (fun _ => v 1) -
        (a.val i).val z (fun _ => v 1) * (b.val i).val z (fun _ => v 0) :=
  oneWedge_apply _ _ _

theorem wedgeOne_anticomm (a b : atlasForms 1) : wedgeOne a b = -wedgeOne b a := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  exact oneWedge_anticomm _ _

end WP.Geometry.ProjectiveWedge
