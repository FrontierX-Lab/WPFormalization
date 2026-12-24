import Papers.WP.Proof.Topology.Crosscut.JordanArcCrossing
import Papers.WP.Proof.Topology.PlanarJordanBridge
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open Set Metric Schoenflies

namespace WP.Topology.DiskCrosscut

local notation "e" => WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph

@[simp] theorem complexPlane_norm (z : ℂ) : ‖e z‖ = ‖z‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

@[simp] theorem complexPlane_zero : e (0 : ℂ) = 0 :=
  Complex.orthonormalBasisOneI.repr.map_zero

def planePath (a : C(unitInterval, ℂ)) : C(unitInterval, Plane) :=
  ⟨fun t => e (a t), (e).continuous.comp a.continuous⟩

@[simp] theorem planePath_apply (a : C(unitInterval, ℂ)) (t : unitInterval) :
    planePath a t = e (a t) := rfl

/-- Transport a compact continuous interval embedding to the upstream precise
arc representation, including both named endpoints. -/
theorem range_isArcBetween (a : C(unitInterval, Plane)) (ha : Function.Injective a) :
    IsArcBetween (Set.range a) (a 0) (a 1) := by
  refine ⟨fun t => a (projIcc 0 1 zero_le_one t),
    (a.continuous.comp continuous_projIcc).continuousOn, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht h
    have h' := ha h
    simpa only [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht,
      Subtype.mk.injEq] using h'
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨projIcc 0 1 zero_le_one t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, by change a (projIcc 0 1 zero_le_one t.val) = a t; rw [projIcc_val]⟩
  · simp only [projIcc_left]
    rfl
  · simp only [projIcc_right]
    rfl

def spherePlaneMap : C(sphere (0 : ℂ) 1, Plane) :=
  ⟨fun z => e z.val, (e).continuous.comp continuous_subtype_val⟩

theorem spherePlaneMap_range : Set.range spherePlaneMap = sphere (0 : Plane) 1 := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    simpa only [spherePlaneMap, ContinuousMap.coe_mk, mem_sphere, dist_zero_right,
      complexPlane_norm] using w.property
  · intro hz
    refine ⟨⟨(e).symm z, ?_⟩, (e).apply_symm_apply z⟩
    have hn : ‖(e).symm z‖ = ‖z‖ := by
      rw [← complexPlane_norm, (e).apply_symm_apply]
    simpa only [mem_sphere, dist_zero_right, hn] using hz

theorem unitSphere_isJordan : IsJordanCurve (sphere (0 : Plane) 1) := by
  rw [← spherePlaneMap_range]
  exact WP.Topology.PlanarJordanBridge.isJordanCurve_range spherePlaneMap
    ((e).injective.comp Subtype.val_injective)

theorem inside_unitSphere : inside (sphere (0 : Plane) 1) = ball 0 1 := by
  have hsep := jordan_curve_theorem unitSphere_isJordan
  have hsub : ball (0 : Plane) 1 ⊆ (sphere 0 1)ᶜ := by
    intro z hz hzs
    exact (mem_ball.mp hz).ne (mem_sphere.mp hzs)
  have hfr : frontier (ball (0 : Plane) 1) ∩ (sphere 0 1)ᶜ = ∅ := by
    rw [frontier_ball _ (by norm_num)]
    exact inter_compl_self _
  have hcomp := Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint
    isOpen_ball (convex_ball (0 : Plane) 1).isPreconnected hsub hfr
    (show (0 : Plane) ∈ ball 0 1 by simp)
  have hin : (0 : Plane) ∈ inside (sphere 0 1) := by
    refine ⟨hsub (by simp), ?_⟩
    rw [hcomp]
    exact isBounded_ball
  exact (hcomp.symm.trans (hsep.connectedComponentIn_eq_inside hin)).symm

end WP.Topology.DiskCrosscut
