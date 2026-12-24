import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.LocalIsometryTransport
import Papers.WP.Proof.Geometry.HyperbolicMetric
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallMetricRigidity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace WP.V5.Stage1.IsometricTransplant

open Set Filter Metric WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- An actual local isometry for the quotient Poincaré metrics has the
upstairs germs used in the spectral transplantation. The proof uses the
original small-ball covering charts on both surfaces. -/
theorem localHyperbolicInverse_of_local_metric_isometry (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {U : Set (ActualPDE.Surface Γ)} {V : Set (ActualPDE.Surface Δ)}
    (hV : IsOpen V) (e : U ≃ₜ V)
    (hMetric : ∀ y : V, ∃ L : Set V, IsOpen L ∧ y ∈ L ∧
      Isometry (fun x : L => (e.symm x.val).val)) :
    LocalHyperbolicInverse Γ Δ e := by
  intro z hz
  let y : V := ⟨OrbitSurface.projection Δ z,hz⟩
  obtain ⟨L,hLo,hyL,hIso⟩ := hMetric y
  obtain ⟨x,hx⟩ := OrbitSurface.projection_surjective Γ (e.symm y).val
  obtain ⟨r,hr,hrIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
  obtain ⟨s,hs,hsIso⟩ := OrbitSurface.exists_ball_projection_isometry Δ z
  let I := OrbitSurface.projection Γ '' ball x r
  have hIo : IsOpen I := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_ball
  let L' := L ∩ (fun w : V => (e.symm w).val) ⁻¹' I
  have hL'o : IsOpen L' := hLo.inter (hIo.preimage (continuous_subtype_val.comp e.symm.continuous))
  have hyL' : y ∈ L' := ⟨hyL,⟨x,mem_ball_self hr,hx⟩⟩
  let D := ball z s ∩ OrbitSurface.projection Δ ⁻¹' ((Subtype.val : V → OrbitSurface Δ) '' L')
  have hDo : IsOpen D := isOpen_ball.inter
    ((hV.isOpenMap_subtype_val _ hL'o).preimage (OrbitSurface.continuous_projection Δ))
  have hzD : z ∈ D := ⟨mem_ball_self hs,⟨y,hyL',rfl⟩⟩
  have htgt (w : D) : ∃ v : V, v ∈ L' ∧ v.val = OrbitSurface.projection Δ w.val := w.property.2
  choose v hv hv_eq using htgt
  have hsrc (w : D) : ∃ p : ℍ, p ∈ ball x r ∧ OrbitSurface.projection Γ p = (e.symm (v w)).val :=
    (hv w).2
  choose f hf hf_eq using hsrc
  have hF : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    calc
      dist (f p) (f q) = dist (OrbitSurface.projection Γ (f p)) (OrbitSurface.projection Γ (f q)) :=
        (hrIso.dist_eq ⟨f p,hf p⟩ ⟨f q,hf q⟩).symm
      _ = dist (v p).val (v q).val := by
        rw [hf_eq, hf_eq]
        exact hIso.dist_eq ⟨v p,(hv p).1⟩ ⟨v q,(hv q).1⟩
      _ = dist p q := by
        rw [hv_eq,hv_eq]
        exact hsIso.dist_eq ⟨p,p.property.1⟩ ⟨q,q.property.1⟩
  obtain ⟨E,hE⟩ := hyperbolic_isometry_extends_open hDo f hF
  refine ⟨E,?_⟩
  filter_upwards [hDo.mem_nhds hzD] with w hw
  let ww : D := ⟨w,hw⟩
  have hΓ : OrbitSurface.projection Γ (E w) = (e.symm (v ww)).val := by
    rw [show E w = f ww from hE ww, hf_eq]
  have hu : OrbitSurface.projection Γ (E w) ∈ U := hΓ ▸ (e.symm (v ww)).property
  have hu' : (⟨OrbitSurface.projection Γ (E w),hu⟩ : U) = e.symm (v ww) := Subtype.ext hΓ
  refine ⟨hu,?_⟩
  rw [hu',e.apply_symm_apply]
  exact hv_eq ww

end WP.V5.Stage1.IsometricTransplant
