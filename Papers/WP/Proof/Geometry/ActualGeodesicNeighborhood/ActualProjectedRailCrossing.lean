import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualFramedGeodesicLine
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ProjectedNetworkDartRails
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.PeriodicGeodesicSpines

/-! A distinct simple periodic geodesic crosses a narrow original edge
rail at most once in its original projected interior crossing window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric Topology Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ}
variable {C : ActualNetworkVertexRails N R angle}

/-- Fix an actual dart and the matching original lift of a simple periodic
geodesic crossing its floor. At every sufficiently small common radial
level, its actual projected intersections in the parameter window form a
subsingleton. -/
theorem actual_projected_dart_rail_transverse_crossing_window
    (G : ActualNetworkEdgeRails C) (ε : ℝ) (hε : 0 < ε)
    (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
      ‖originalLiftedDartRail G d (s.val, r)‖ < 1)
    (d : NetworkDart N) (w : I)
    (h₀ : 0 < (originalDartRailCoordinate G d w).val)
    (h₁ : (originalDartRailCoordinate G d w).val < 1)
    (A B : ℂ) (hAB : A ≠ B) (hFrame : (G d.1).frame = kleinOrientedEdgeFrame A B hAB)
    (b : ℝ → ℍ) (hb : Isometry b) (L : ℝ) (hL : 0 < L)
    (hPeriodic : Function.Periodic (OrbitSurface.projection Γ ∘ b) L)
    (hSimple : InjOn (OrbitSurface.projection Γ ∘ b) (Ico 0 L))
    (t : ℝ) (hMeet : klein (b t) =
      originalLiftedDartRail G d ((originalDartRailCoordinate G d w).val, 0))
    (hDistinct : range ((C _ (N.start_vertex d.1)).lift (G d.1).initial) ≠ range b) :
    ∃ (U : Set I) (δ : ℝ), IsOpen U ∧ w ∈ U ∧ 0 < δ ∧
      ∀ r : I, r.val < δ →
        ((fun u : I => projectedNetworkDartRail G ε hε hWidth d (u,r)) '' U ∩
          range (OrbitSurface.projection Γ ∘ b)).Subsingleton := by
  let E := G d.1
  let s := originalDartRailCoordinate G d w
  have hAt : E.frame (klein (b t)) = (s.val,0) := by
    rw [hMeet]
    exact E.frame_strip_zero (!d.2) s
  obtain ⟨η,hη,hUnique⟩ := E.transverse_lifted_geodesic_slice (!d.2)
    A B hAB hFrame s h₀ h₁ b hb t hAt hDistinct
  obtain ⟨V,ρ,hV,htV,hρ,_,hClean⟩ :=
    exists_clean_actual_periodic_geodesic_sheet Γ b hb L hL hPeriodic hSimple t
  let ζ (p : I × I) := ((originalDartRailCoordinate G d p.1).val,
    originalDartRailRadius d (ε/2) p.2)
  let Z (p : I × I) := originalLiftedDartRail G d (ζ p)
  let F := projectedNetworkDartRail G ε hε hWidth d
  have hζ : Continuous ζ :=
    (continuous_subtype_val.comp ((originalDartRailCoordinate G d).continuous.comp
      continuous_fst)).prodMk ((originalDartRailRadius d (ε/2)).continuous.comp continuous_snd)
  have hZ : Continuous Z := (originalLiftedDartRail G d).continuous.comp hζ
  have hZero : originalDartRailRadius d (ε/2) 0 = 0 := by
    cases d.2 <;> simp [originalDartRailRadius,dartSignedRadius]
  have hζW : ζ (w,0) = (s.val,0) := by exact Prod.ext rfl hZero
  have hZW : Z (w,0) = klein (b t) := by
    dsimp only [Z]
    rw [hζW]
    exact hMeet.symm
  have hFW : F (w,0) = OrbitSurface.projection Γ (b t) := by
    exact projectedKleinRail_eq_projection _ _ _ _ (w,0) (b t) hZW
  have hKOpen : IsOpen (klein '' ball (b t) ρ) := by
    have hKlein : IsOpenMap klein := by
      change IsOpenMap ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
      exact isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
    exact hKlein _ isOpen_ball
  let O := (Z ⁻¹' (klein '' ball (b t) ρ)) ∩ (F ⁻¹' V) ∩
    ζ ⁻¹' (Ioo (s.val-η) (s.val+η) ×ˢ Ioo (-η) η)
  have hO : IsOpen O := ((hKOpen.preimage hZ).inter (hV.preimage F.continuous)).inter
    ((isOpen_Ioo.prod isOpen_Ioo).preimage hζ)
  have hwO : (w,0) ∈ O := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change Z (w,0) ∈ klein '' ball (b t) ρ
      rw [hZW]
      exact mem_image_of_mem klein (mem_ball_self hρ)
    · change F (w,0) ∈ V
      rwa [hFW]
    · change ζ (w,0) ∈ Ioo (s.val-η) (s.val+η) ×ˢ Ioo (-η) η
      rw [hζW]
      exact ⟨⟨sub_lt_self _ hη,lt_add_of_pos_right _ hη⟩,⟨neg_lt_zero.mpr hη,hη⟩⟩
  obtain ⟨U,T,hU,hw,hT,hT₀,hProduct⟩ := mem_nhds_prod_iff'.mp (hO.mem_nhds hwO)
  obtain ⟨δ,hδ,hδT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds hT₀)
  refine ⟨U,δ,hU,hw,hδ,?_⟩
  intro r hr x hx y hy
  obtain ⟨u,hu,huX⟩ := hx.1
  obtain ⟨v,hv,hvY⟩ := hy.1
  have hrT : r ∈ T := by
    apply hδT
    change dist r.val (0 : ℝ) < δ
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg r.property.1] using hr
  have hData (p : I) (hp : p ∈ U) : (p,r) ∈ O := hProduct ⟨hp,hrT⟩
  have hLift (p : I) (hp : p ∈ U) (hβ : F (p,r) ∈ range (OrbitSurface.projection Γ ∘ b)) :
      ∃ z ∈ range b, Z (p,r) = klein z ∧ F (p,r) = OrbitSurface.projection Γ z := by
    have hpO := hData p hp
    obtain ⟨z,hz,hZp⟩ := hpO.1.1
    have hFp : F (p,r) = OrbitSurface.projection Γ z :=
      projectedKleinRail_eq_projection _ _ _ _ (p,r) z hZp.symm
    exact ⟨z,hClean z hz (hFp ▸ hpO.1.2) (hFp ▸ hβ),hZp.symm,hFp⟩
  change F (u,r) = x at huX
  change F (v,r) = y at hvY
  obtain ⟨x',hx',hZx,hFx⟩ := hLift u hu (by rw [huX]; exact hx.2)
  obtain ⟨y',hy',hZy,hFy⟩ := hLift v hv (by rw [hvY]; exact hy.2)
  have hU₁ := (hData u hu).2.1
  have hV₁ := (hData v hv).2.1
  have hR₀ := (hData u hu).2.2
  have hX : klein x' ∈ (fun q => E.strip (!d.2) (q,(ζ (u,r)).2)) ''
      Ioo (s.val-η) (s.val+η) ∩ klein '' range b :=
    ⟨⟨(ζ (u,r)).1,hU₁,hZx⟩,mem_image_of_mem _ hx'⟩
  have hY : klein y' ∈ (fun q => E.strip (!d.2) (q,(ζ (u,r)).2)) ''
      Ioo (s.val-η) (s.val+η) ∩ klein '' range b :=
    ⟨⟨(ζ (v,r)).1,hV₁,hZy⟩,mem_image_of_mem _ hy'⟩
  have he := klein_injective (hUnique _ hR₀ hX hY)
  exact huX.symm.trans (hFx.trans ((congrArg (OrbitSurface.projection Γ) he).trans
    (hFy.symm.trans hvY)))

end WP.V5.Stage1.GeodesicNeighborhood
