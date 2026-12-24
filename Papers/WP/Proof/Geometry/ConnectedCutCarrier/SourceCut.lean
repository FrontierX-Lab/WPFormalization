import Papers.WP.Proof.Geometry.ConnectedCutCarrier.SLComponent
import Papers.WP.Proof.External.ShortSupportingPieceGeometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCut
open Set
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

local notation "E" => WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l
local notation "e" => WP.V5.Stage1.CoherentLift.primitiveEquiv B.surface hc B.curves l
local notation "FSL" F => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F

theorem source_trace_mem_iff (q : OrbitSurface l.group) (γ : B.curves.Primitive) :
    (E) q ∈ B.curves.trace γ ↔ q ∈ Classes.trace l.group ((e) γ) := by
  have he := WP.V5.Stage1.CoherentLift.primitiveEquiv_trace B.surface hc B.curves l γ
  constructor
  · intro hq
    obtain ⟨p, hp, heq⟩ := he.symm ▸ hq
    exact (E).injective heq ▸ hp
  · intro hq
    exact he ▸ (show (E) q ∈ (E) '' Classes.trace l.group ((e) γ) from ⟨q, hq, rfl⟩)

/-- The finite cut consists of the SAME actual physical traces under E. -/
theorem source_cut_mem_iff (F : Finset B.curves.Primitive) (q : OrbitSurface l.group) :
    (E) q ∈ carrier B F ↔ q ∈ FiniteCut.cutTrace l.group (FSL F) := by
  constructor
  · intro hq
    obtain ⟨γ, hγ, hqγ⟩ := mem_iUnion₂.mp hq
    refine ⟨(e) γ, ?_, (source_trace_mem_iff B hc l q γ).mp hqγ⟩
    exact Finset.mem_map.mpr ⟨γ, hγ, rfl⟩
  · intro hq
    obtain ⟨c, hcF, hqc⟩ := hq
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hcF
    exact mem_iUnion₂.mpr ⟨γ, hγ, (source_trace_mem_iff B hc l q γ).mpr hqc⟩

theorem source_cut_complement_preimage (F : Finset B.curves.Primitive) :
    (E) ⁻¹' (carrier B F)ᶜ = FiniteCut.GlobalFactory.complement l.group (FSL F) := by
  ext q
  exact not_congr (source_cut_mem_iff B hc l F q)

theorem source_projection_cutOpen_iff (F : Finset B.curves.Primitive) (z : ℍ) :
    B.surface.project z ∉ carrier B F ↔ z ∈ FiniteCut.cutOpen l.group (FSL F) :=
  not_congr (source_cut_mem_iff B hc l F (OrbitSurface.projection l.group z))

end WP.V5.Stage1.ConnectedCut
