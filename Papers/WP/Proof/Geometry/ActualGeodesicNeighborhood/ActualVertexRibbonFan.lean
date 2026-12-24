import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualAngularRotation
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonVertexSector

/-! The actual angular order and the verified complex-plane sector model
give all half-corners of an original vertex in its single Klein sheet. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.Geometry.CircularSectors

/-- At an original vertex of valence at least two, midpoint guides for all
successive actual darts form the full local half-corner fan. The pairwise
seam coordinates are the ones used by the original network rotation. -/
theorem exists_actual_vertex_ribbon_fan {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ))
    (angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ) (h : ∀ p, Injective (angle p))
    (p : OrbitSurface Γ) (hAngle : ActualVertexAngles N p (angle p))
    (hTwo : ∃ d e : DartAt N p, d ≠ e) :
    ∃ (n : ℕ) (σ : Fin n ≃ DartAt N p) (z : ℍ) (ρ : ℝ)
      (endpoint : DartAt N p → ℂ) (rail guide : Fin n → ℂ),
      OrbitSurface.projection Γ z = p ∧ 0 < ρ ∧
      InjOn (OrbitSurface.projection Γ) (Metric.ball z ρ) ∧
      (∀ i, endpoint (σ i) = klein z + ‖endpoint (σ i) - klein z‖ • rail i) ∧
      klein '' ((OrbitSurface.projection Γ ⁻¹' N.support) ∩ Metric.ball z ρ) =
        (⋃ i, segment ℝ (klein z) (endpoint (σ i))) ∩ (klein '' Metric.ball z ρ) ∧
      (∀ i, (networkAngularRotation N angle h).successor (σ i).val =
        (σ (finRotate _ i)).val) ∧
      (∀ i, 0 < cross (rail i) (guide i) ∧ 0 < cross (guide i) (rail (finRotate _ i))) ∧
      (⋃ i, positiveCone (rail i) (guide i) ∪
        positiveCone (guide i) (rail (finRotate _ i))) = univ := by
  obtain ⟨n,σ,hMono,hNext⟩ := exists_sorted_angular_darts N angle h p
  obtain ⟨d,e,hde⟩ := hTwo
  have hFin : (σ.symm d).val ≠ (σ.symm e).val := fun he => hde (σ.symm.injective (Fin.ext he))
  have hn : 2 ≤ n := by
    have hd := (σ.symm d).isLt
    have he := (σ.symm e).isLt
    omega
  obtain ⟨z,ρ,endpoint,hz,hρ,hπ,hEnd,hStar,hArg⟩ := hAngle
  let a := angle p ∘ σ
  let rail (i : Fin n) := unitRay (a i)
  let guide (i : Fin n) := unitRay ((a i + cyclicSectorEnd a i) / 2)
  have hEndpoint (i : Fin n) : endpoint (σ i) = klein z + ‖endpoint (σ i) - klein z‖ • rail i := by
    rw [show rail i = unitRay (angle p (σ i)) from rfl,hArg,unitRay,Complex.real_smul,
      Complex.norm_mul_exp_arg_mul_I]
    abel
  have hWidth (i : Fin n) : a i < a ⟨0,by omega⟩ + 2 * Real.pi := by
    change angle p (σ i) < angle p (σ ⟨0,by omega⟩) + 2 * Real.pi
    rw [hArg,hArg]
    linarith only [Complex.arg_le_pi (endpoint (σ i) - klein z),
      Complex.neg_pi_lt_arg (endpoint (σ ⟨0,by omega⟩) - klein z)]
  have hRays (i : Fin n) : rail (finRotate _ i) = unitRay (cyclicSectorEnd a i) :=
    (unitRay_cyclicSectorEnd a i).symm
  have hGap (i : Fin n) : a i < cyclicSectorEnd a i ∧ cyclicSectorEnd a i < a i + 2 * Real.pi :=
    cyclic_angle_gap hn a hMono hWidth i
  refine ⟨n,σ,z,ρ,endpoint,rail,guide,hz,hρ,hπ,hEndpoint,?_,hNext,?_,?_⟩
  · have hUnion : (⋃ i, segment ℝ (klein z) (endpoint (σ i))) =
        ⋃ d, segment ℝ (klein z) (endpoint d) :=
      σ.surjective.iUnion_comp (fun d : DartAt N p => segment ℝ (klein z) (endpoint d))
    rw [hUnion]
    exact hStar
  · intro i
    rw [hRays]
    exact oriented_corner_midpoint (hGap i).1 (hGap i).2
  · simp_rw [hRays]
    exact cyclic_midpoint_cones_cover_plane hn a hMono hWidth

end WP.V5.Stage1.GeodesicNeighborhood
