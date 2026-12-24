import Papers.WP.Proof.Geometry.ActualCorePI1.SourceInterior

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CorePI1
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group F)
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "P₀" => FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z hz HF hs hd
local notation "P" => IntrinsicULift.sourcePiece B hc l P₀
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "D" => FiniteCut.pieceDomain l.group F z
local notation "E" => CoherentLift.sourceIsometry B.surface hc l

/-- The literal actual original intrinsic point maps to its SAME complete
subgroup quotient, forgetting only the domain restriction and ULift. -/
def sourceCutFullOrbitMap : C((P).model.surface.Point, OrbitSurface K) where
  toFun p := p.down.val
  continuous_toFun := continuous_subtype_val.comp (IntrinsicULift.pointEquiv (P₀).model.surface.Point).continuous

/-- The ACTUAL induced π₁ map is bijective, including all original
physical boundary basepoints. This composes only proved real maps. -/
theorem sourceCutFullOrbitMap_pi1_bijective (p : (P).model.surface.Point) :
    Function.Bijective (FundamentalGroup.map (sourceCutFullOrbitMap B hc l F hs hd z hz) p) := by
  let e := (IntrinsicULift.pointEquiv (P₀).model.surface.Point).toHomeomorph
  change Function.Bijective (FundamentalGroup.map
    ((orbitInclusion K D).comp (⟨e, e.continuous⟩ : C((P).model.surface.Point, (P₀).model.surface.Point))) p)
  rw [pi1_map_comp]
  obtain ⟨x, hx⟩ := restrictedProjection_surjective K D p.down
  have hK := orbitInclusion_pi1_bijective K D (FiniteCut.pieceDomain_invariant l.group F z)
    (FiniteCut.pieceDomain_geodesicallyConvex l.group F z) x
  rw [hx] at hK
  exact hK.comp (pi1_map_homeomorph_bijective e p)

/-- Exact original source projection compatibility on the TRUE domain. -/
theorem sourceCutFullOrbitMap_project (x : ℍ) (hx : x ∈ D) :
    sourceCutFullOrbitMap B hc l F hs hd z hz ((P).model.surface.project x) =
      OrbitSurface.projection K x :=
  FiniteCut.finiteCutQuotientSurface_project_value l.group HF F hs hd z hz x hx

/-- The entire actual original point map factors through the SAME real
matrix subgroup inclusion and the SAME source isometry. -/
theorem sourceCutPoint_factorization (p : (P).model.surface.Point) :
    (P).point p = (E) (SubgroupLoops.inclusion K l.group (FiniteCut.pieceGroup_le l.group F z)
      (sourceCutFullOrbitMap B hc l F hs hd z hz p)) := rfl

/-- The actual original point map commutes with projection on every
point of the literal closed piece domain. -/
theorem sourceCutPoint_project (x : ℍ) (hx : x ∈ D) :
    (P).point ((P).model.surface.project x) = B.surface.project x := by
  exact congrArg (CoherentLift.sourceIsometry B.surface hc l)
    (FiniteCut.IntrinsicBoundary.intrinsicPiece_project l.group F z hz HF hs hd x hx)

end WP.V5.Stage1.CorePI1
