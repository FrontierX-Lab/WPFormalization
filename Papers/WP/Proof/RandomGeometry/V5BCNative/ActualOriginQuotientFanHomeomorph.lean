import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientSideGluing
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Quotient

/-! The finite gluing of the original physical triangles recovers the
actual topology of the complete marked quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "π" => OrbitSurface.projection S.lift.group

/-- Local finiteness holds in the actual upper half-plane topology. -/
theorem actual_origin_lifted_fan_locally_finite_upstairs :
    LocallyFinite (fun t : ActualOriginLiftedFanCell S i =>
      {z : ℍ | klein z ∈ actualOriginLiftedFanTriangle S i t}) := by
  intro z
  let K := klein '' closedBall z 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image continuous_klein
  have hD : K ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨w,_,rfl⟩
    simpa using klein_norm_lt_one w
  refine ⟨ball z 1,ball_mem_nhds z one_pos,
    (actual_origin_lifted_fan_locally_finite S i K hK hD).subset ?_⟩
  rintro t ⟨w,hw,ht⟩
  exact ⟨klein w,hw,⟨w,ball_subset_closedBall ht,rfl⟩⟩

/-- Projection from the finite closed fan is closed by actual deck saturation. -/
theorem actual_origin_closed_fan_projection_closedMap :
    IsClosedMap (actualOriginClosedFanProjection S i) := by
  intro A hA
  let T (t : ActualOriginQuotientFanCell S i) : Set ℍ :=
    {z | klein z ∈ actualOriginLiftedFanTriangle S i (t,1)}
  let B (t : ActualOriginQuotientFanCell S i) :=
    (Subtype.val : T t → ℍ) '' ((fun p : T t => (⟨t,p⟩ : ActualOriginClosedFanPoint S i)) ⁻¹' A)
  have hB (t : ActualOriginQuotientFanCell S i) : IsClosed (B t) := by
    have hTC : IsClosed (T t) := by
      change IsClosed (klein ⁻¹' actualOriginLiftedFanTriangle S i (t,1))
      apply IsClosed.preimage continuous_klein
      unfold actualOriginLiftedFanTriangle actualOriginFramedFanTriangle
      exact ((Set.toFinite (_ : Set ℂ)).isCompact_convexHull ℝ).isClosed
    exact hTC.isClosedMap_subtype_val _ (isClosed_sigma_iff.mp hA t)
  have hSub (t : ActualOriginLiftedFanCell S i) :
      t.2 • B t.1 ⊆ {z : ℍ | klein z ∈ actualOriginLiftedFanTriangle S i t} := by
    rw [actual_origin_lifted_fan_closed_eq_smul S i t]
    apply smul_set_mono
    rintro w ⟨p,hp,rfl⟩
    have hT := p.property
    change klein (p : ℍ) ∈ actualOriginLiftedFanTriangle S i (t.1,1) at hT
    change klein (p : ℍ) ∈ convexHull ℝ (range (actualOriginQuotientFanVertex S i t.1))
    rw [←actual_origin_quotient_fan_triangle_eq_hull S i t.1]
    simpa only [actualOriginLiftedFanTriangle,actualOriginLiftedFanFrame,Subgroup.coe_one,one_mul]
      using hT
  have hSat : π ⁻¹' (actualOriginClosedFanProjection S i '' A) =
      ⋃ t : ActualOriginLiftedFanCell S i, t.2 • B t.1 := by
    ext z
    constructor
    · rintro ⟨⟨t,x⟩,hx,he⟩
      obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ (x : ℍ) z).mp he
      exact mem_iUnion.mpr ⟨(t,g),x,⟨x,hx,rfl⟩,hg⟩
    · intro h
      obtain ⟨⟨t,g⟩,w,⟨x,hx,he⟩,hg⟩ := mem_iUnion.mp h
      refine ⟨⟨t,x⟩,hx,?_⟩
      exact (OrbitSurface.projection_eq_iff Γ (x : ℍ) z).mpr ⟨g,he ▸ hg⟩
  rw [←(OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.isClosed_preimage,hSat]
  apply ((actual_origin_lifted_fan_locally_finite_upstairs S i).subset hSub).isClosed_iUnion
  intro t
  have hClosed : IsClosedMap (fun z : ℍ => t.2 • z) :=
    IsClosedMap.of_inverse (continuous_const_smul t.2⁻¹)
      (smul_inv_smul t.2) (inv_smul_smul t.2)
  exact hClosed _ (hB t.1)

/-- Projection from the original closed triangles is a genuine quotient map. -/
theorem actual_origin_closed_fan_projection_quotientMap
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) :
    IsQuotientMap (actualOriginClosedFanProjection S i) := by
  apply (actual_origin_closed_fan_projection_closedMap S i).isQuotientMap
  · exact continuous_sigma fun _ => (OrbitSurface.continuous_projection Γ).comp
      continuous_subtype_val
  · intro q
    obtain ⟨t,z,hz,hT⟩ := actual_origin_quotient_fan_closed_cover S i hf q
    have hZ : klein z ∈ actualOriginLiftedFanTriangle S i (t,1) := by
      simp only [actualOriginLiftedFanTriangle,actualOriginLiftedFanFrame,Subgroup.coe_one,one_mul]
      exact hT
    exact ⟨⟨t,z,hZ⟩,hz⟩

/-- The exact side gluing is homeomorphic to the original complete quotient. -/
def actualOriginFanSideQuotientHomeomorph
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤) :
    Quotient (actualOriginFanSideGluing S i) ≃ₜ OrbitSurface Γ :=
  (Homeomorph.Quotient.congrRight (r := actualOriginFanSideGluing S i)
      (r' := Setoid.ker (actualOriginClosedFanProjection S i))
      (actual_origin_fan_side_identified_iff_projection_eq S i)).trans
    (Topology.IsQuotientMap.homeomorph
      (f := ⟨actualOriginClosedFanProjection S i,
        (actual_origin_closed_fan_projection_quotientMap S i hf).continuous⟩)
      (actual_origin_closed_fan_projection_quotientMap S i hf))

end WP.V5.Brownian.BC
