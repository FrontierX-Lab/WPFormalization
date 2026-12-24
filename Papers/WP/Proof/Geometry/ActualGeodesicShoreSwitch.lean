import Papers.WP.Proof.Geometry.ActualKleinAffineRayCoordinates
import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog
import Mathlib.Topology.Order.IntermediateValue

/-! A true transverse geodesic passes from one signed shore of the
original lifted wall to the other. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- A signed affine Klein height is strictly monotone on any transverse
original complete geodesic oriented by its isometric parameter. -/
theorem original_klein_wall_height_strict_mono_or_anti
    (a : ℝ → ℍ) (ha : Isometry a) (b : ℂ →ᴬ[ℝ] ℝ) (s q : ℝ)
    (hs : b (klein (a s)) = 0) (hq : b (klein (a q)) ≠ 0) :
    StrictMono (fun t => b (klein (a t))) ∨ StrictAnti (fun t => b (klein (a t))) := by
  let p := a s
  have hB : b.contLinear ≠ 0 := by
    intro h
    have hEq := b.contLinear_map_vsub (klein (a q)) (klein p)
    rw [h, zero_apply, hs, vsub_eq_sub, sub_zero] at hEq
    exact hq hEq.symm
  obtain ⟨E,hE,hCoord⟩ := exists_original_klein_coordinates_with_wall b p hs hB
  obtain ⟨m,hm⟩ := original_klein_transverse_line_is_graph p (a q) E a ha
    (mem_range_self s) (mem_range_self q) (by rw [hCoord]; exact hq)
  have hInjective : Function.Injective (fun t => b (klein (a t))) := by
    intro u v huv
    change b (klein (a u)) = b (klein (a v)) at huv
    have h₂ : (E (klein (a u) - klein p)).2 = (E (klein (a v) - klein p)).2 := by
      rw [hCoord,hCoord,huv]
    have h₁ : (E (klein (a u) - klein p)).1 = (E (klein (a v) - klein p)).1 := by
      rw [(hm _).mp (mem_range_self u), (hm _).mp (mem_range_self v), h₂]
    exact ha.injective (hE.injective (Prod.ext h₁ h₂))
  exact Continuous.strictMono_of_inj (b.continuous.comp (continuous_klein.comp ha.continuous))
    hInjective

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- Entering and leaving an actual transverse contact have opposite
literal cut signs in the same lift of the old cuff. -/
theorem original_geodesic_crossing_switches_cutLiftSide
    (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] (c : Classes.Primitive Δ) (g : Δ)
    (a : ℝ → ℍ) (ha : Isometry a) (u s v q : ℝ) (hu : u < s) (hv : s < v)
    (hs : a s ∈ axisLift Δ c g) (hq : a q ∉ axisLift Δ c g) :
    cutLiftSide Δ (a u) c g = !(cutLiftSide Δ (a v) c g) := by
  let b := boundaryAxisAffine (liftFrame Δ c g)
  have hIff (t : ℝ) : b (klein (a t)) = 0 ↔ a t ∈ axisLift Δ c g := by
    rw [axisLift_eq_normalized]
    exact boundaryAxisAffine_zero_iff _ _
  have hs₀ := (hIff s).mpr hs
  obtain hMono | hAnti := original_klein_wall_height_strict_mono_or_anti a ha b s q hs₀
    ((hIff q).not.mpr hq)
  · have hu₀ : b (klein (a u)) < 0 := hs₀ ▸ hMono hu
    have hv₀ : 0 < b (klein (a v)) := hs₀ ▸ hMono hv
    change decide (b (klein (a u)) < 0) = !decide (b (klein (a v)) < 0)
    simp only [hu₀,hv₀.not_gt,decide_true,decide_false,Bool.not_false]
  · have hu₀ : 0 < b (klein (a u)) := hs₀ ▸ hAnti hu
    have hv₀ : b (klein (a v)) < 0 := hs₀ ▸ hAnti hv
    change decide (b (klein (a u)) < 0) = !decide (b (klein (a v)) < 0)
    simp only [hu₀.not_gt,hv₀,decide_true,decide_false,Bool.not_true]

end WP.Geometry.HyperbolicModel.FiniteCut
