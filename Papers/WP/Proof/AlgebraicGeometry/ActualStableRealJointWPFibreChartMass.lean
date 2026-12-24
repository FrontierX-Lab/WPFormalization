import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreBranchArea

/-! The old-point area in a filled disk, with at most countably many puncture parameters. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function _root_.Topology MeasureTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Liouville
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Surface

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ
local notation "O" => oldPoint Γ
local notation "μ" => OrbitSurface.area Γ
local notation "U" => OpenPartialHomeomorph (FilledPoint Γ) ℂ

variable (e : OpenPartialHomeomorph (FilledPoint Γ) ℂ)

def projectedChart : OrbitSurface Γ → ℂ := e ∘ oldPoint Γ

def projectedSet : Set (OrbitSurface Γ) := oldPoint Γ ⁻¹' e.source

theorem projected_open : IsOpen (projectedSet e) :=
  e.open_source.preimage (continuous_oldPoint Γ)

theorem projected_continuous : ContinuousOn (projectedChart e) (projectedSet e) :=
  e.continuousOn.comp (continuous_oldPoint Γ).continuousOn (fun _ h => h)

def chartMass : Measure ℂ := ((μ).restrict (projectedSet e)).map (projectedChart e)

theorem chartMass_apply {s : Set ℂ} (hs : MeasurableSet s) (ht : s ⊆ e.target) :
    chartMass e s = μ (O ⁻¹' (e.symm '' s)) := by
  have hm := (projected_open e).measurableSet
  rw [chartMass, Measure.map_apply_of_aemeasurable
    ((projected_continuous e).aemeasurable hm) hs, Measure.restrict_apply' hm]
  congr 1
  ext p
  constructor
  · rintro ⟨hp,hp'⟩
    exact ⟨_,hp,e.left_inv hp'⟩
  · rintro ⟨z,hz,he⟩
    change e (O p) ∈ s ∧ O p ∈ e.source
    rw [← he, e.right_inv (ht hz)]
    exact ⟨hz,e.map_target (ht hz)⟩

def chartOrdinary := e.target ∩ e.symm ⁻¹' range (oldPoint Γ)

theorem chartOrdinary_eq :
    chartOrdinary e = projectedChart e '' projectedSet e := by
  ext z
  constructor
  · rintro ⟨hz,p,hp⟩
    exact ⟨p,show O p ∈ e.source from hp.symm ▸ e.map_target hz,
      (congrArg e hp).trans (e.right_inv hz)⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨e.map_source hp,p,(e.left_inv hp).symm⟩

theorem chartOrdinary_open : IsOpen (chartOrdinary e) :=
  e.isOpen_inter_preimage_symm (oldPoint_isOpenEmbedding Γ).isOpen_range

theorem chartOrdinary_ae : chartOrdinary e =ᵐ[volume] e.target := by
  let _ := countable_original_cusp_classes Γ
  have hz : (e '' range (newPoint Γ)).Countable := (countable_range _).image e
  have h : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ e '' range (newPoint Γ) :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hz.measure_zero volume)
  filter_upwards [h] with z hz
  apply propext
  refine ⟨fun ht => ht.1,fun ht => ⟨ht,?_⟩⟩
  change e.symm z ∈ range (O)
  cases he : e.symm z with
  | inl p => exact ⟨p,rfl⟩
  | inr c => exact (hz ⟨_,⟨c,rfl⟩,(congrArg e he.symm).trans (e.right_inv ht)⟩).elim

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
