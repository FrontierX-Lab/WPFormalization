import Papers.WP.Proof.Spectral.ActualFilledLowSpace.Space

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLowSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.RawLowSpace WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledLinearH1
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ModifiedArea WP.V5.Spectral.WeakRealForm
open WP.V5.Spectral.ShortCollarSelection WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance oldRealDiscrete : DiscreteTopology C.lift.group:=C.discrete
local instance oldRealFree : IsCancelSMul C.lift.group ℍ:=C.free
local instance oldRealFiniteArea : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group):=⟨(source_actual_area_finite C).lt_top⟩
local instance oldRealMeasurable : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance oldRealBorel : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))

def oldRealFunction (t:ℝ) (v:realPartSpace (filledLowSpace C hG t)) : OrbitSurface C.lift.group→ℂ :=
  fun q=>(v.val (oldPoint C.lift.group q):ℂ)

lemma oldRealFunction_mem (t:ℝ) (v:realPartSpace (filledLowSpace C hG t)) :
    oldRealFunction C hG t v∈rawWindow C.lift.group hG t := by
  have hc: (fun p=>(v.val p:ℂ))∈filledLowSpace C hG t:=
    real_cast_mem _ (filledLowSpace_conjugate C hG t) v
  exact filledLowSpace_old_mem C hG t ⟨_,hc⟩

lemma oldRealFunction_smooth (t:ℝ) (v:realPartSpace (filledLowSpace C hG t)) :
    ActualPDE.IsSmoothSquareIntegrable C.lift.group (oldRealFunction C hG t v):=
  rawWindow_smooth C.lift.group hG t ⟨_,oldRealFunction_mem C hG t v⟩

lemma realPart_center_zero (t:ℝ) (v:realPartSpace (filledLowSpace C hG t)) (d:ParabolicCuspClass C.lift.group) :
    v.val (newPoint C.lift.group d)=0 := by
  obtain ⟨f,hf⟩:=v.property
  have he:=congrFun hf (newPoint C.lift.group d)
  change (f.val (newPoint C.lift.group d)).re=v.val (newPoint C.lift.group d) at he
  rw [filledLowSpace_center_zero C hG t f d] at he
  exact he.symm

/-- Whole point equality, including every original filled center. -/
lemma oldRealFunction_extension (t:ℝ) (v:realPartSpace (filledLowSpace C hG t)) :
    extendFunction C (oldRealFunction C hG t v)=(fun p=>(v.val p:ℂ)) := by
  funext p
  cases p with
  | inl q=>
    change extendFunction C (oldRealFunction C hG t v) (oldPoint C.lift.group q)=(v.val (oldPoint C.lift.group q):ℂ)
    rw [extendFunction_old]
    rfl
  | inr d=>
    change extendFunction C (oldRealFunction C hG t v) (newPoint C.lift.group d)=(v.val (newPoint C.lift.group d):ℂ)
    rw [extend_new_zero,realPart_center_zero,Complex.ofReal_zero]

/-- Restriction/cast into the REAL scalar restriction of the genuine
original complex raw space. Realness is pointwise, not assumed mass
orthogonality of separate Re/Im eigenvectors. -/
def oldRealMap (t:ℝ) : realPartSpace (filledLowSpace C hG t)→ₗ[ℝ]
    (rawWindow C.lift.group hG t).restrictScalars ℝ where
  toFun v:=⟨oldRealFunction C hG t v,oldRealFunction_mem C hG t v⟩
  map_add' v w:=by apply Subtype.ext;funext q;exact Complex.ofReal_add _ _
  map_smul' a v:=by apply Subtype.ext;funext q;apply Complex.ext <;> simp [oldRealFunction]

private lemma raw_restrict_C1 (t:ℝ) (f:(rawWindow C.lift.group hG t).restrictScalars ℝ) :
    ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f.val) UpperHalfPlane.upperHalfPlaneSet :=
  (rawWindow_smooth C.lift.group hG t ⟨f.val,f.property⟩).1.of_le (by simp)

def lowDerivative (t:ℝ) (d:WP.V5.Stage1.FermiCollar.ClassicalTargets.Plane) :
    realPartSpace (filledLowSpace C hG t)→ₗ[ℝ](ℕ→WP.V5.Stage1.FermiCollar.ClassicalTargets.Plane→ℝ) :=
  (derivativeMap C ((rawWindow C.lift.group hG t).restrictScalars ℝ) (raw_restrict_C1 C hG t) d).comp (oldRealMap C hG t)

lemma lowDerivative_eq (t:ℝ) (d:WP.V5.Stage1.FermiCollar.ClassicalTargets.Plane)
    (v:realPartSpace (filledLowSpace C hG t)) :
    lowDerivative C hG t d v=maskedFamily C (oldRealFunction C hG t v) d := rfl
end WP.V5.Spectral.FilledLowSpace
