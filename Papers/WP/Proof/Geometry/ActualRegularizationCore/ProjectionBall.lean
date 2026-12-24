import Papers.WP.Proof.Geometry.ActualRegularizationCore.Coverage
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.RegularizationCore
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ShortCollarSelection
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

/-- A uniform actual deck-displacement bound gives a genuine isometric
quotient ball and exact original area transport. This is proved from the
literal quotient metric, not inserted as an injectivity-radius field. -/
theorem original_projection_ball_of_large_movers (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (z : ℍ) (d : ℝ) (hd : 0 < d)
    (hmove : ∀ gamma : Γ, gamma ≠ 1 → d ≤ dist z ((gamma:SL(2,ℝ)) • z)) :
    Isometry (fun p : ball z (d/8) => OrbitSurface.projection Γ (p:ℍ)) ∧
    MeasurePreserving (OrbitSurface.projection Γ) (volume.restrict (ball z (d/8)))
      ((OrbitSurface.area Γ).restrict (ball (OrbitSurface.projection Γ z) (d/8))) := by
  have hi : Isometry (fun p : ball z (d/8) => OrbitSurface.projection Γ (p:ℍ)) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    change dist (OrbitSurface.projection Γ (x:ℍ)) (OrbitSurface.projection Γ (y:ℍ)) = dist (x:ℍ) (y:ℍ)
    obtain ⟨gamma,hgamma⟩ := OrbitSurface.exists_dist_projection_eq Γ (x:ℍ) (y:ℍ)
    change dist (OrbitSurface.projection Γ (x:ℍ)) (OrbitSurface.projection Γ (y:ℍ)) =
      dist (x:ℍ) ((gamma:SL(2,ℝ)) • (y:ℍ)) at hgamma
    by_cases hg : gamma = 1
    · simpa only [hg,Subgroup.coe_one,one_smul] using hgamma
    have hx : dist z (x:ℍ) < d/8 := by simpa only [Metric.mem_ball,dist_comm] using x.property
    have hy : dist z (y:ℍ) < d/8 := by simpa only [Metric.mem_ball,dist_comm] using y.property
    have hxy : dist (x:ℍ) (y:ℍ) < d/4 := by
      have h := dist_triangle (x:ℍ) z (y:ℍ)
      rw [dist_comm (x:ℍ) z] at h
      linarith
    have hp := OrbitSurface.dist_projection_le Γ (x:ℍ) (y:ℍ)
    rw [hgamma] at hp
    have h1 := dist_triangle z (x:ℍ) ((gamma:SL(2,ℝ)) • z)
    have h2 := dist_triangle (x:ℍ) ((gamma:SL(2,ℝ)) • (y:ℍ)) ((gamma:SL(2,ℝ)) • z)
    rw [(isometry_smul ℍ (gamma:SL(2,ℝ))).dist_eq,dist_comm (y:ℍ) z] at h2
    have hbase := hmove gamma hg
    exfalso
    linarith
  refine ⟨hi,?_⟩
  have hinj : InjOn (OrbitSurface.projection Γ) (ball z (d/8)) := by
    intro x hx y hy heq
    exact congrArg Subtype.val (hi.injective (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) heq)
  have hm := OrbitSurface.measurePreserving_projection_area_restrict Γ isOpen_ball.measurableSet hinj
  rwa [OrbitSurface.image_ball_projection] at hm

/-- The actual source's unchanged region has ONE fixed positive original
isometric/area-preserving radius, independent of genus and cusp count. -/
theorem source_unchanged_uniform_projection_ball
    {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
    (z : ℍ) (hz : OrbitSurface.projection C.lift.group z ∈ unchangedOldRegion C) :
    letI := C.discrete
    letI := C.free
    Isometry (fun p : ball z (collarDelta/8) => OrbitSurface.projection C.lift.group (p:ℍ)) ∧
    MeasurePreserving (OrbitSurface.projection C.lift.group) (volume.restrict (ball z (collarDelta/8)))
      ((OrbitSurface.area C.lift.group).restrict
        (ball (OrbitSurface.projection C.lift.group z) (collarDelta/8))) := by
  have := C.discrete
  have := C.free
  exact original_projection_ball_of_large_movers C.lift.group z collarDelta collarDelta_positive
    (unchanged_all_deck_displacement C z hz)
section OriginalWPSource
universe u v w
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving.Wrappers
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)

/-- Direct original WP-source endpoint, for EVERY stable g/n and point,
using its literal SAME sourceLift and internally selected labeled cusp data.
No geometry/count conclusion is installed as a source field. -/
theorem wp_source_unchanged_uniform_projection_ball (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (z : ℍ)
    (hz : OrbitSurface.projection (sourceLift W g n hs X).group z ∈
      unchangedOldRegion ((W.typeData g n hs).sourceCusps X)) :
    Isometry (fun p : ball z (collarDelta/8) =>
      OrbitSurface.projection (sourceLift W g n hs X).group (p:ℍ)) ∧
    MeasurePreserving (OrbitSurface.projection (sourceLift W g n hs X).group)
      (volume.restrict (ball z (collarDelta/8)))
      ((OrbitSurface.area (sourceLift W g n hs X).group).restrict
        (ball (OrbitSurface.projection (sourceLift W g n hs X).group z) (collarDelta/8))) :=
  source_unchanged_uniform_projection_ball ((W.typeData g n hs).sourceCusps X) z hz
end OriginalWPSource

end WP.V5.Spectral.RegularizationCore
