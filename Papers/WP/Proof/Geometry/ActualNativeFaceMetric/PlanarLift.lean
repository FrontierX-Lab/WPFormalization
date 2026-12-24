import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.PlanarOpen
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Papers.WP.Proof.Geometry.HyperbolicLoops
import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.NativeFaceMetric
open Set MeasureTheory _root_.Topology
open WP.Geometry.HyperbolicModel

/-- A true continuous injection from the ordinary plane into the actual
hyperbolic plane is an open embedding. The ordinary planar-IOD input is
used through its already-proved EACH-open-subdomain adapter. -/
theorem complex_hyperbolic_openEmbedding (f : ℂ → ℍ)
    (hf : Continuous f) (hi : Function.Injective f) : IsOpenEmbedding f := by
  let eX : ℂ ≃ₜ (univ : Set (ℝ × ℝ)) :=
    Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.Set.univ _).symm
  let eY : ℍ ≃ₜ (univ : Set (ℝ × ℝ)) :=
    Axial.CyclicCoordinates.planeCoordinates.trans (Homeomorph.Set.univ _).symm
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hf hi
    (WP.V5.Stage1.CollarInjectivity.homeomorphic_planar_isOpenMap eX eY isOpen_univ f hf hi)

/-- Genuine plane-face metric lift into the ACTUAL complete subgroup
quotient. The inclusion i is a normal isometry; it will be PROVED for the
actual native face, not stored as a desired new source field.
The section is open embedded, preserves the SAME actual area via the
original quotient measure, and is locally isometric for the given metric.
No complete-domain assumption is made about a partial intrinsic core. -/
theorem planar_isometric_cover_section
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {X : Type u} [MetricSpace X] (e : X ≃ₜ ℂ)
    (i : X → OrbitSurface Γ) (hi : Isometry i) :
    ∃ L : C(X,ℍ), IsOpenEmbedding L ∧
      (∀ x, OrbitSurface.projection Γ (L x) = i x) ∧
      OrbitSurface.area Γ (range i) = volume (range L) ∧
      (∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
        ∀ y ∈ V, ∀ z ∈ V, dist (L y) (L z) = dist y z) := by
  let f : C(ℂ,OrbitSurface Γ) := ⟨i ∘ e.symm,hi.continuous.comp e.symm.continuous⟩
  obtain ⟨z0,hz0⟩ := OrbitSurface.projection_surjective Γ (f 0)
  let cov := (Loops.projection_isQuotientCoveringMap Γ).isCoveringMap
  obtain ⟨F,⟨_hF0,hF⟩,_hu⟩ := cov.existsUnique_continuousMap_lifts f 0 z0 hz0
  have hFi (z : ℂ) : OrbitSurface.projection Γ (F z) = f z := congrFun hF z
  have hFinj : Function.Injective F := by
    intro a b hab
    apply e.symm.injective
    apply hi.injective
    exact (hFi a).symm.trans ((congrArg (OrbitSurface.projection Γ) hab).trans (hFi b))
  have hFo : IsOpenEmbedding F := complex_hyperbolic_openEmbedding F F.continuous hFinj
  let L : C(X,ℍ) := F.comp ⟨e,e.continuous⟩
  have hLo : IsOpenEmbedding L := hFo.comp e.isOpenEmbedding
  have hLi (x : X) : OrbitSurface.projection Γ (L x) = i x := by
    change OrbitSurface.projection Γ (F (e x)) = i x
    simpa only [f,ContinuousMap.coe_mk,Function.comp_apply,Homeomorph.symm_apply_apply]
      using hFi (e x)
  have hpi : InjOn (OrbitSurface.projection Γ) (range L) := by
    rintro a ⟨x,rfl⟩ b ⟨y,rfl⟩ hab
    have hxy : x = y := hi.injective ((hLi x).symm.trans (hab.trans (hLi y)))
    exact congrArg L hxy
  have hr : OrbitSurface.projection Γ '' range L = range i := by
    rw [←Set.range_comp]
    exact congrArg Set.range (funext hLi)
  have harea : OrbitSurface.area Γ (range i) = volume (range L) := by
    rw [←hr]
    exact OrbitSurface.area_image Γ hLo.isOpen_range.measurableSet hpi
  refine ⟨L,hLo,hLi,harea,?_⟩
  intro x
  obtain ⟨r,hr,hisom⟩ := OrbitSurface.exists_ball_projection_isometry Γ (L x)
  let V : Set X := L ⁻¹' Metric.ball (L x) r
  refine ⟨V,Metric.isOpen_ball.preimage L.continuous,Metric.mem_ball_self hr,?_⟩
  intro y hy z hz
  have hd := hisom.dist_eq ⟨L y,hy⟩ ⟨L z,hz⟩
  change dist (OrbitSurface.projection Γ (L y)) (OrbitSurface.projection Γ (L z)) =
    dist (L y) (L z) at hd
  rw [hLi y,hLi z,hi.dist_eq] at hd
  exact hd.symm

end WP.V5.Stage1.NativeFaceMetric
