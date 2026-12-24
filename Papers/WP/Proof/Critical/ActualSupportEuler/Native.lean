import Papers.WP.Proof.Topology.CoreGenerator.NativeHurewiczEuler
import Papers.WP.Proof.Geometry.ActualCorePI1.Topology
import Papers.WP.Proof.Critical.ActualSupportEuler.Transport

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.SupportEuler
open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open FiniteCut FiniteCut.OriginalBD
open WP.External.ShortFundamentalGroupGeometry

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "B" => borderedGeometry Δ F z hz hf hs hd

/-- Path connectedness of the actual CLOSED cut completion is constructed
from its genuine convex domain and literal surjective quotient projection. -/
theorem native_pathConnectedSpace : PathConnectedSpace (B).surface.Point := by
  have hne : (pieceDomain Δ F z).Nonempty :=
    ⟨z, subset_closure (mem_cutComponent Δ F z hz)⟩
  let : ContractibleSpace (pieceDomain Δ F z) :=
    CorePI1.domain_contractible (pieceDomain Δ F z) (pieceDomain_geodesicallyConvex Δ F z) hne
  exact (restrictedProjection_surjective (pieceGroup Δ F z) (pieceDomain Δ F z)).pathConnectedSpace
    (continuous_restrictedProjection (pieceGroup Δ F z) (pieceDomain Δ F z))

/-- The complete original surface-generator interface is now constructed
on the SAME genuine cut completion; no generator bound is an external field. -/
theorem native_surfaceClassics : SurfaceFundamentalGroupClassics (B) := by
  let : PathConnectedSpace (B).surface.Point := native_pathConnectedSpace Δ F z hz hf hs hd
  exact ⟨CoreGenerator.native_generator_bound Δ F z hz hf hs hd⟩

end WP.V5.Stage1.SupportEuler
