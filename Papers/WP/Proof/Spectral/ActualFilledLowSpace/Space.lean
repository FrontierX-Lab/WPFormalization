import Papers.WP.Proof.Spectral.RawLowSpace.Mass
import Papers.WP.Proof.Geometry.ActualFilledRayleigh.Source
import Papers.WP.Proof.Spectral.NormalWeakH1RealForm.Source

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
local instance spaceDiscrete : DiscreteTopology C.lift.group:=C.discrete
local instance spaceFree : IsCancelSMul C.lift.group ℍ:=C.free
local instance spaceFiniteArea : IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group):=⟨(source_actual_area_finite C).lt_top⟩
local instance spaceMeasurable : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance spaceBorel : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))

/-- The SAME original zero-at-centers extension is complex linear. -/
def filledExtension : (OrbitSurface C.lift.group→ℂ)→ₗ[ℂ](FilledPoint C.lift.group→ℂ) where
  toFun:=extendFunction C
  map_add' f g:=extension_add C f g
  map_smul' c f:=by
    funext p
    cases p with
    | inl q=>
      change extendFunction C (c • f) (oldPoint C.lift.group q)=c • extendFunction C f (oldPoint C.lift.group q)
      rw [extendFunction_old,extendFunction_old]
      rfl
    | inr d=>
      change extendFunction C (c • f) (newPoint C.lift.group d)=c • extendFunction C f (newPoint C.lift.group d)
      rw [extend_new_zero,extend_new_zero,smul_zero]

lemma filledExtension_injective : Function.Injective (filledExtension C) := by
  intro f g hfg
  funext q
  have he:=congrFun hfg (oldPoint C.lift.group q)
  simpa only [filledExtension,LinearMap.coe_mk,AddHom.coe_mk,extendFunction_old] using he

def filledLowSpace (t:ℝ) : Submodule ℂ (FilledPoint C.lift.group→ℂ) :=
  (rawWindow C.lift.group hG t).map (filledExtension C)

instance filledLowSpace_finite (t:ℝ) : FiniteDimensional ℂ (filledLowSpace C hG t) := by
  unfold filledLowSpace
  infer_instance

/-- No loss or factor TWO in the original complex multiplicity. -/
theorem filledLowSpace_dimension_minus_one_eq_original_count (t:ℝ) :
    ((Module.finrank ℂ (filledLowSpace C hG t)-1:ℕ):ℝ≥0∞)=
      ActualOperator.lowEnergyMeasure C.lift.group hG {e|e.val ≤ t} := by
  have hd:Module.finrank ℂ (filledLowSpace C hG t)=Module.finrank ℂ (rawWindow C.lift.group hG t):=
    (Submodule.equivMapOfInjective (filledExtension C) (filledExtension_injective C) (rawWindow C.lift.group hG t)).finrank_eq.symm
  rw [hd]
  exact rawWindow_dimension_minus_one_eq_original_count C.lift.group hG t

lemma filledLowSpace_center_zero (t:ℝ) (f:filledLowSpace C hG t) (d:ParabolicCuspClass C.lift.group) :
    f.val (newPoint C.lift.group d)=0 := by
  obtain ⟨g,hg,hgf⟩:=f.property
  have he:=congrFun hgf (newPoint C.lift.group d)
  exact he.symm.trans (extend_new_zero C g d)

lemma filledLowSpace_old_mem (t:ℝ) (f:filledLowSpace C hG t) :
    (fun q=>f.val (oldPoint C.lift.group q))∈rawWindow C.lift.group hG t := by
  obtain ⟨g,hg,hgf⟩:=f.property
  have he:(fun q=>f.val (oldPoint C.lift.group q))=g := by
    funext q
    exact (congrFun hgf (oldPoint C.lift.group q)).symm.trans (extendFunction_old C g q)
  rw [he]
  exact hg

lemma filledLowSpace_conjugate (t:ℝ) (f:filledLowSpace C hG t) :
    (fun p=>star (f.val p))∈filledLowSpace C hG t := by
  obtain ⟨g,hg,hgf⟩:=f.property
  refine ⟨(fun q=>star (g q)),rawWindow_conjugate C.lift.group hG t ⟨g,hg⟩,?_⟩
  funext p
  rw [←congrFun hgf p]
  cases p with
  | inl q=>
    change extendFunction C (fun q=>star (g q)) (oldPoint C.lift.group q)=star (extendFunction C g (oldPoint C.lift.group q))
    rw [extendFunction_old,extendFunction_old]
  | inr d=>
    change extendFunction C (fun q=>star (g q)) (newPoint C.lift.group d)=star (extendFunction C g (newPoint C.lift.group d))
    rw [extend_new_zero,extend_new_zero,star_zero]
end WP.V5.Spectral.FilledLowSpace
