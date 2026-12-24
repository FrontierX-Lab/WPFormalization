import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberAngularComparison
import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuffOrientation

/-! A primitive angular comparison on the genuine native quotient fixes
the entire real affine parameter in the original covering. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open Axial PhysicalCuspLabels
open WP.V5.Stage1.FermiCollar

/-- The literal real phase path has no extra varying deck term after
fixing its original lift at one point. -/
theorem original_real_curve_lift_from_pointwise_projection
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (u v : ℝ → ℍ) (hu : Continuous u) (hv : Continuous v)
    (hProjection : ∀ t, OrbitSurface.projection Δ (u t) = OrbitSurface.projection Δ (v t)) :
    ∃ δ : Δ, ∀ t, u t = (δ : SL(2, ℝ)) • v t := by
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Δ (v 0) (u 0)).mp (hProjection 0).symm
  have hEq : OrbitSurface.projection Δ ∘ u =
      OrbitSurface.projection Δ ∘ (fun t => (δ : SL(2, ℝ)) • v t) := by
    funext t
    exact (hProjection t).trans (OrbitSurface.projection_smul Δ δ (v t)).symm
  have he := (OrbitSurface.projection_isCoveringMap Δ).eq_of_comp_eq
    hu ((continuous_const_smul (δ : SL(2, ℝ))).comp hv) hEq 0 hδ.symm
  exact ⟨δ,congrFun he⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ)) (z : ℍ) (i : BoundaryCutLift Γ F z)

omit [DiscreteTopology Γ] in
/-- The original source representative begins at a fixed phase of its
actual normalized SL frame and has exactly the same positive arclength. -/
theorem native_cutLiftAxis_framed_phase :
    ∃ b : ℝ, ∀ t, cutLiftAxis Γ i.val.1.val i.val.2 t =
      actualCutLiftFrame Γ i.val.1.val i.val.2 • Axial.axis (t+b) := by
  obtain ⟨b,hb⟩ := nativeFermi_axis_phase Γ F z i
  have hl := Classes.length_pos Γ i.val.1.val
  have he (s : ℝ) : fermiPoint 0 s = Axial.axis s := by
    apply UpperHalfPlane.ext_re_im <;> simp [fermiPoint,Axial.axis]
  refine ⟨b,fun t => ?_⟩
  rw [hb,actualCutLiftFermiChart_symm_frame,← mul_div_assoc,mul_div_cancel_left₀ _ hl.ne',
    he,add_comm b t]

variable (Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F' : Finset (Classes.Primitive Λ)) (z' : ℍ) (j : BoundaryCutLift Λ F' z')

local notation "D'" => pieceGroup Λ F' z'
local notation "u" => cutLiftAxis Γ i.val.1.val i.val.2
local notation "v" => cutLiftAxis Λ j.val.1.val j.val.2
local notation "P" => actualCutLiftFrame Γ i.val.1.val i.val.2
local notation "Q" => actualCutLiftFrame Λ j.val.1.val j.val.2

omit [DiscreteTopology Γ] in
/-- Affine angular matching along actual native quotient cuff curves
lifts to the whole exact physical axis in the original SL frames. -/
theorem original_framed_cut_axis_lift_affine
    (H : ℍ ≃ₜ ℍ) (a b : ℝ)
    (hProjection : ∀ t, OrbitSurface.projection D' (H (u t)) =
      OrbitSurface.projection D' (v (a*t+b))) :
    ∃ (δ : D') (s : ℝ), ∀ t, H (P • Axial.axis t) =
      ((δ : SL(2, ℝ)) * Q) • Axial.axis (a*t+s) := by
  obtain ⟨δ,hδ⟩ := original_real_curve_lift_from_pointwise_projection D'
    (fun t => H (u t)) (fun t => v (a*t+b))
    (H.continuous.comp (cutLiftAxis_isometry Γ i.val.1.val i.val.2).continuous)
    ((cutLiftAxis_isometry Λ j.val.1.val j.val.2).continuous.comp
      ((continuous_const.mul continuous_id).add continuous_const)) hProjection
  obtain ⟨c,hc⟩ := native_cutLiftAxis_framed_phase Γ F z i
  obtain ⟨d,hd⟩ := native_cutLiftAxis_framed_phase Λ F' z' j
  refine ⟨δ,b+d-a*c,fun t => ?_⟩
  have h := hδ (t-c)
  rw [hc,hd,sub_add_cancel,← mul_smul] at h
  have he : a*(t-c)+b+d = a*t+(b+d-a*c) := by ring
  rwa [he] at h

end WP.V5.Local.MarkedReference
