import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.ComponentTransport
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CyclicMetric
open Set _root_.Topology WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2,ℝ))

/-- The actual subgroup of the ORIGINAL matrix group preserving the actual
preimage component. No metric, area or cylinder property is a field. -/
def componentGroup (U : Set (OrbitSurface Γ)) (x : ℍ) : Subgroup SL(2,ℝ) :=
  (MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x)).map Γ.subtype

theorem componentGroup_le (U : Set (OrbitSurface Γ)) (x : ℍ) : componentGroup Γ U x ≤ Γ := by
  rintro g ⟨δ,_hδ,rfl⟩
  exact δ.property

/-- The true original deck action permutes the true connected components. -/
theorem deck_image_component (U : Set (OrbitSurface Γ)) (x : ℍ)
    (hx : OrbitSurface.projection Γ x ∈ U) (g : Γ) :
    (fun w : ℍ => g • w) '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x =
      connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) (g • x) := by
  have hInv : (fun w : ℍ => g • w) '' (OrbitSurface.projection Γ ⁻¹' U) =
      OrbitSurface.projection Γ ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      change OrbitSurface.projection Γ (g • v) ∈ U
      rwa [OrbitSurface.projection_smul]
    · intro hw
      refine ⟨g⁻¹ • w,?_,smul_inv_smul g w⟩
      change OrbitSurface.projection Γ (g⁻¹ • w) ∈ U
      rwa [OrbitSurface.projection_smul]
  have h := (Homeomorph.smul (g : SL(2,ℝ))).image_connectedComponentIn
    (show x ∈ OrbitSurface.projection Γ ⁻¹' U from hx)
  change (fun w : ℍ => g • w) '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x =
    connectedComponentIn ((fun w : ℍ => g • w) '' (OrbitSurface.projection Γ ⁻¹' U)) (g • x) at h
  rwa [hInv] at h

/-- One true return of a point in a component forces actual component
stabilization. This is not a selected subgroup hypothesis. -/
theorem mem_component_stabilizer_of_point (U : Set (OrbitSurface Γ)) (x : ℍ)
    (g : Γ) (p : ℍ) (hp : p ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x)
    (hgp : g • p ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) :
    g ∈ MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) := by
  change (fun w : ℍ => g • w) '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x = _
  calc
    _ = (fun w : ℍ => g • w) '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) p :=
      congrArg _ (connectedComponentIn_eq hp)
    _ = connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) (g • p) :=
      deck_image_component Γ U p (connectedComponentIn_subset (OrbitSurface.projection Γ ⁻¹' U) x hp) g
    _ = _ := (connectedComponentIn_eq hgp).symm

theorem componentGroup_invariant (U : Set (OrbitSurface Γ)) (x : ℍ) :
    ConvexDomain.Invariant (componentGroup Γ U x)
      (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) := by
  intro δ p hp
  obtain ⟨g,hg,he⟩ := Subgroup.mem_map.mp δ.property
  change (δ : SL(2,ℝ)) • p ∈ _
  rw [←he]
  exact (show (fun w : ℍ => g • w) '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x = _ from hg).subset ⟨p,hp,rfl⟩

/-- Exact original fibres on the actual component. In particular the map
into the original quotient is genuinely injective on its subgroup image. -/
theorem component_projection_eq_iff (U : Set (OrbitSurface Γ)) (x p q : ℍ)
    (hp : p ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x)
    (hq : q ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) x) :
    OrbitSurface.projection (componentGroup Γ U x) p = OrbitSurface.projection (componentGroup Γ U x) q ↔
      OrbitSurface.projection Γ p = OrbitSurface.projection Γ q := by
  rw [OrbitSurface.projection_eq_iff,OrbitSurface.projection_eq_iff]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨⟨g,componentGroup_le Γ U x g.property⟩,hg⟩
  · rintro ⟨g,hg⟩
    have hm := mem_component_stabilizer_of_point Γ U x g p hp (hg.symm ▸ hq)
    exact ⟨⟨g,Subgroup.mem_map.mpr ⟨g,hm,rfl⟩⟩,hg⟩

end WP.V5.Stage1.CyclicMetric
