import Papers.WP.Proof.Local.NativeCoreCoordinates.CoreCoordinates
import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface

/-! Apply the actual coordinate producer to the LITERAL finite-cut factory.
The coherent matrices are retained, with only their subgroup equality
transported. Core equality is an intermediate normal geometry condition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.NativeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

/-- A genuine equality transport of the SAME coherent real matrices. -/
def withNativeGroup (Gamma:Subgroup PSL2) (l:SL2Lift Gamma)
    (H:Subgroup SL(2,ℝ)) (h:H=l.group) : SL2Lift Gamma where
  group:=H
  equivalence:=(MulEquiv.subgroupCongr h).trans l.equivalence
  projects a:=by
    exact l.projects (MulEquiv.subgroupCongr h a)

variable (Gamma:SurfaceGroup) (l:SL2Lift Gamma.val.group)
  (hGamma:QuotientGeometrySpecification Gamma)
  (Delta:Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (hf:OrbitSurface.area Delta univ≠⊤) (F:Finset (Classes.Primitive Delta))
  (hs:∀a∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta a).axis)
    (Ico 0 (Classes.length Delta a)))
  (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace Delta a) (Classes.trace Delta b))
  (z:ℍ) (hz:z∈cutOpen Delta F)
  (hGroup:pieceGroup Delta F z=l.group)
  (hCore:pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group)

/-- Full normal CoreCoordinateRealization is a proved output for the SAME
actual finite cut; no desired isometry/area/fibre equation is assumed. -/
def finiteCutCoreCoordinates : CoreCoordinateRealization
    (finiteCutQuotientSurface Delta hf F hs hd z hz) Gamma := by
  letI : DiscreteTopology (withNativeGroup Gamma.val.group l _ hGroup).group :=
    inferInstanceAs (DiscreteTopology (pieceGroup Delta F z))
  letI : IsCancelSMul (withNativeGroup Gamma.val.group l _ hGroup).group ℍ :=
    inferInstanceAs (IsCancelSMul (pieceGroup Delta F z) ℍ)
  exact actualCoreCoordinates Gamma (withNativeGroup Gamma.val.group l _ hGroup) hGamma
    (pieceDomain Delta F z) hCore
    (pieceDomain_invariant Delta F z) (pieceDomain_closed Delta F z)
    (pieceDomain_geodesicallyConvex Delta F z) (pieceDomain_interior_nonempty Delta F z hz)
    (pieceDomain_locallyGeodesicBoundary Delta F hs hd z hz) (pieceDomain_finite_area Delta hf F z hz)
end WP.V5.NativeCoordinates
