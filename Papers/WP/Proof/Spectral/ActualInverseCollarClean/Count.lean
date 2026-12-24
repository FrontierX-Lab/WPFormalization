import Papers.WP.Proof.Spectral.ActualInverseCollar.Whole

/-! SAME actual PDE count with unused metric/pointed/ODE data projected
away. The original filled carrier, topology, atlas, weight and area remain. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.InverseCollarClean
open WP WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.NetLowCount WP.V5.Geometry.ConformalNormal
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- Actual whole-omega smoothness. No chosen metric or pointed record. -/
def actualSmoothReal (f:FilledPoint C.lift.group→ℝ):Prop:=
 Continuous f ∧∀i:ℕ,ContDiffOn ℝ (⊤:ℕ∞)
   (fun z:ℂ=>f (((actualAtlas C).chart i).symm z)) ((actualAtlas C).chart i).target

/-- The actual SAME positive PDE expression -w^-1 Delta in the original
preferred complex charts, with the original computed first-chart index. -/
def actualPositiveLaplacian (f:FilledPoint C.lift.group→ℝ) (p:FilledPoint C.lift.group):ℝ:=
 -euclideanLaplacian (fun z:ℂ=>f (((actualAtlas C).chart (chartIndex (actualAtlas C) p)).symm z))
   (((actualAtlas C).chart (chartIndex (actualAtlas C) p)) p)/pointWeight (actualWeight C) p

/-- ALL actual finite positive smooth PDE families, with repeated
energies and actual derived area; no eigenfamily is a supplied field. -/
def HasActualPositiveEigenfamily (s:ℝ)(k:ℕ):Prop:=
 ∃f:Fin k→C(FilledPoint C.lift.group,ℝ),∃lam:Fin k→ℝ,
  (∀i,actualSmoothReal C (f i)) ∧
  (∀i x,actualPositiveLaplacian C (f i) x=lam i*f i x) ∧
  (∀i,lam i∈Ioc (0:ℝ) s) ∧
  ∀i j,(∫x,f i x*f j x ∂areaMeasure (actualWeight C))=if i=j then 1 else 0

/-- The SAME N_M, directly from its actual PDE/atlas/weight/area. -/
def actualPositiveEigenCount (s:ℝ):ℕ∞:=
 sSup ((fun k:ℕ=>(k:ℕ∞)) '' {k:ℕ|HasActualPositiveEigenfamily C s k})

/-- Dirty helper only: all metric/pointed projections are definitionally
unused in the old count. This identity is not a clean associated head. -/
lemma actual_count_eq_original (root:FilledPoint C.lift.group)(s:ℝ):
 actualPositiveEigenCount C s=
 positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization s:=by
 rfl

/-- Exact same physical measure, supplied by the original OWN area proof. -/
lemma actual_count_area : areaMeasure (actualWeight C)=filledModifiedMeasure C:=
 actual_weight_area_eq_modified_measure C

end WP.V5.Spectral.InverseCollarClean
