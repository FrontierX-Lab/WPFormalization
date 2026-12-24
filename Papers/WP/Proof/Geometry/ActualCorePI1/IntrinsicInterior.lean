import Papers.WP.Proof.Geometry.ActualCorePI1.SubgroupNaturality
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Boundary
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CorePI1
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

/-- Genuine ULift transport of the ENTIRE actual intrinsic interior. -/
def liftedInteriorHomeomorph (B : BorderedGeometry.{0, 0}) :
    intrinsicInterior (IntrinsicULift.liftBordered.{u,v} B) ≃ₜ intrinsicInterior B :=
  (IntrinsicULift.pointEquiv.{u} B.surface.Point).toHomeomorph.subtype
    (fun p => by
      rcases p with ⟨q⟩
      exact IntrinsicULift.mem_liftInterior B q)

section FiniteCut
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Δ F)
local notation "B" => FiniteCut.OriginalBD.borderedGeometry Δ F z hz hf hs hd
local notation "Γ" => FiniteCut.pieceGroup Δ F z
local notation "D" => FiniteCut.pieceDomain Δ F z

/-- The actual native intrinsic-interior subtype is homeomorphic to the
SAME genuine component orbit image; all maps are literal subtype maps. -/
def finiteCutInteriorOrbitHomeomorph :
    intrinsicInterior B ≃ₜ FiniteCut.componentOrbitImage Δ F z where
  toFun p := ⟨p.val.val, (FiniteCut.IntrinsicBoundary.mem_intrinsicInterior Δ F z hz hf hs hd p.val).mp p.property⟩
  invFun p := by
    refine ⟨⟨p.val, ?_⟩, ?_⟩
    · obtain ⟨x, hx, he⟩ := p.property
      exact ⟨x, subset_closure hx, he⟩
    · exact (FiniteCut.IntrinsicBoundary.mem_intrinsicInterior Δ F z hz hf hs hd _).mpr p.property
  left_inv p := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv p := by apply Subtype.ext; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The exact native intrinsic point map restricted to its true interior
is a genuine homeomorphism onto its actual ambient component image. -/
def finiteCutInteriorAmbientHomeomorph :
    intrinsicInterior B ≃ₜ FiniteCut.ambientComponentImage Δ F z :=
  (finiteCutInteriorOrbitHomeomorph Δ hf F hs hd z hz).trans
    (FiniteCut.componentOrbitHomeomorph Δ F z)

theorem finiteCutInteriorAmbientHomeomorph_apply (p : intrinsicInterior B) :
    (finiteCutInteriorAmbientHomeomorph Δ hf F hs hd z hz p).val =
      FiniteCut.closedPieceAmbientMap Δ F z p.val := rfl
end FiniteCut
end WP.V5.Stage1.CorePI1
