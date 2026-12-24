import Papers.WP.Proof.Local.FiberLocalization.Bound
import Papers.WP.Proof.Local.CoreMarking.Boundary
import Papers.WP.Proof.Local.IntrinsicFiber.ActualCoreTube

/-! The ordinary finite-core tube area formula on the original quotient.
The exact closed metric band around the original cut core is measured in
the same coherent geometric action. Each actual formal boundary contributes
one primitive period times sinh of the width. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Local.IntrinsicFiber.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.FiberLocalization
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

set_option warningAsError false in
/-- Normal area identity for the literal actual finite geodesic-cut Nielsen
core and its SAME complete effective quotient. beta enumerates ALL actual
intrinsic boundary circles and their primitive physical periods, so two
ambient-coincident formal germs are not identified. Cusps stay in core area;
only the positive-boundary funnels contribute L*sinh r. The full quotient
need not be cofinite. This is NOT a desired rooted-fiber count inequality. -/
theorem native_core_neighborhood_area
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta UpperHalfPlane]
    (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c≠d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
    (z : UpperHalfPlane) (hz : z ∈ cutOpen Delta F)
    (Gamma : SurfaceGroup)
    (hGroup : sourceDeck (finiteCutQuotientSurface Delta hf F hs hd z hz)=Gamma.val.group)
    (hCore : (finiteCutQuotientSurface Delta hf F hs hd z hz).domain=
      CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface Delta hf F hs hd z hz)))
    {k : ℕ} (beta : BoundarySystem Gamma k) (r : ℝ) (hr : 0≤r) :
    area Gamma (coreNeighborhood Gamma (finiteCutQuotientSurface Delta hf F hs hd z hz).domain
      (source_core_invariant (finiteCutQuotientSurface Delta hf F hs hd z hz) Gamma hGroup) r)=
      (finiteCutQuotientSurface Delta hf F hs hd z hz).area univ+
        ENNReal.ofReal ((∑ i : Fin k, beta.lengths i)*Real.sinh r) := by
  let l := finiteCutCoherentLift Delta hf F hs hd z hz Gamma hGroup
  let : DiscreteTopology l.group := by
    change DiscreteTopology (pieceGroup Delta F z)
    infer_instance
  let : IsCancelSMul l.group UpperHalfPlane := by
    change IsCancelSMul (pieceGroup Delta F z) UpperHalfPlane
    infer_instance
  let C := pieceDomain Delta F z
  have hC : C = CoreCover.coreDomain Gamma.val.group := by
    rw [← hGroup]
    exact hCore
  have ho : z ∈ interior C := by
    change z ∈ interior (pieceDomain Delta F z)
    rw [pieceDomain_interior_eq_component Delta F z hz]
    exact mem_cutComponent Delta F z hz
  rw [finite_cut_neighborhood_area_transfer Delta hf F hs hd z hz Gamma hGroup r,
    finite_cut_native_core_area Delta hf F hs hd z hz]
  exact actual_labeled_core_neighborhood_area Gamma l beta C hC z ho
    (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)
    (pieceDomain_geodesicallyConvex Delta F z)
    (pieceDomain_locallyGeodesicBoundary Delta F hs hd z hz) r hr

end WP.V5.Local.IntrinsicFiber.Classical
