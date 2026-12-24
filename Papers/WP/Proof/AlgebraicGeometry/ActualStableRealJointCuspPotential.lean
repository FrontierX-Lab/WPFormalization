import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointActual
import Papers.WP.Proof.External.Classical.ActualWPPrimitiveFromJumps

/-! Test an independently supplied cusp representative against the actual logarithmic line.
The existence of such a geometric representative and its local potentials is a separate task. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows

abbrev FormTwo (hr : 2 < 2 * g + n) := (charts hr).C.closedForms 2

def CuspLaw (w : FormTwo hr) : Type :=
  LocalGaugePotential (charts hr).C w.val ((2 * Real.pi ^ 2) • lineGaugeJump (logarithmicLine hr))

def SliceLaw (w Ω : FormTwo hr) (L : Fin n → ℝ) : Type :=
  LocalGaugePotential (charts hr).C (Ω.val - w.val)
    (∑ i, (L i ^ 2 / 2) • lineGaugeJump ((charts hr).X.line i ((charts hr).frames i)))

def cuspClass (w : FormTwo hr) : DegreeTwo hr := ((charts hr).C.exactForms 2).mkQ w

theorem cusp_comparison (w : FormTwo hr) (h : CuspLaw hr w) :
    cuspClass hr w = (2 * Real.pi ^ 2) • logarithmic hr := by
  obtain ⟨η, he⟩ := cusp_form_primitive (logarithmicConnection hr) w h
  exact WP.AlgebraicGeometry.actualCurvatureComparison (logarithmicConnection hr) w η he

def classesFromCusp (w : FormTwo hr) (h : CuspLaw hr w) : DMClasses.{0} g n :=
  realizedOfCompact hr (actual_compact hr) (cuspClass hr w) (cusp_comparison hr w h)

theorem classesFromCusp_mixed (w : FormTwo hr) (h : CuspLaw hr w) (m : ℕ) (d : Fin n → ℕ) :
    mixedIntegral (classesFromCusp hr w h) m d = actualMixed hr m d :=
  actual_realized hr _ _ m d

theorem classesFromCusp_eq (w w' : FormTwo hr) (h : CuspLaw hr w) (h' : CuspLaw hr w') :
    classesFromCusp hr w h = classesFromCusp hr w' h' := by
  have e := (cusp_comparison hr w h).trans (cusp_comparison hr w' h').symm
  let F : {v : DegreeTwo hr // v = (2 * Real.pi ^ 2) • logarithmic hr} → DMClasses.{0} g n :=
    fun v => realizedOfCompact hr (actual_compact hr) v.val v.property
  let a : {v : DegreeTwo hr // v = (2 * Real.pi ^ 2) • logarithmic hr} :=
    ⟨_, cusp_comparison hr w h⟩
  let b : {v : DegreeTwo hr // v = (2 * Real.pi ^ 2) • logarithmic hr} :=
    ⟨_, cusp_comparison hr w' h'⟩
  exact congrArg F (show a = b from Subtype.ext e)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
