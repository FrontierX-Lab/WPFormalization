import Papers.WP.Proof.Local.BorderedSource.SingletonWaistComponents
import Papers.WP.Proof.Topology.PlanarJordanBridge

/-! Reading actual singleton cut components in one faithful plane chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.Topology.PlanarJordanBridge

/-- The full projected trace is the whole Jordan circle in the given
injective chart, by reduction modulo the physical period. -/
theorem singleton_cut_mem_iff_norm_eq_one
    (Γ : SurfaceGroup) (a : PSLAxis Γ) (z : OrbitSurface Γ → ℂ) (hZinj : Function.Injective z)
    (hD : ∀ t : unitInterval, z (projection Γ (a.axis ((t:ℝ)*a.period))) = (circleParam (t:ℝ)).val)
    (x : OrbitSurface Γ) :
    x ∈ downstairsCut Γ (fun _ : Fin 1 => a) ↔ ‖z x‖ = 1 := by
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  constructor
  · intro hx
    change x ∈ ⋃ _ : Fin 1, pslAxisTrace Γ a at hx
    obtain ⟨_,_,⟨s,rfl⟩,rfl⟩ := mem_iUnion.mp hx
    let u := toIcoMod a.period_pos 0 s
    have hu := toIcoMod_mem_Ico' a.period_pos s
    have hp : Function.Periodic (projection Γ ∘ a.axis) a.period := by
      intro t
      change projection Γ (a.axis (t+a.period)) = projection Γ (a.axis t)
      rw [←a.translates]
      exact projection_smul Γ a.deck _
    have hPer : projection Γ (a.axis u) = projection Γ (a.axis s) :=
      hp.sub_zsmul_eq (toIcoDiv a.period_pos 0 s)
    let t : unitInterval := ⟨u/a.period,div_nonneg hu.1 a.period_pos.le,
      (div_le_iff₀ a.period_pos).mpr (by simpa only [one_mul] using hu.2.le)⟩
    have hT : (t:ℝ)*a.period = u := div_mul_cancel₀ _ a.period_pos.ne'
    change ‖z (projection Γ (a.axis s))‖ = 1
    rw [←hPer,←hT]
    rw [show z (projection Γ (a.axis ((t:ℝ)*a.period))) = (circleParam (t:ℝ)).val from hD t]
    simpa only [mem_sphere,dist_zero_right] using (circleParam (t:ℝ)).property
  · intro hx
    let v : sphere (0:ℂ) 1 := ⟨z x,by simpa only [mem_sphere,dist_zero_right] using hx⟩
    obtain ⟨t,ht,he⟩ := circleParam_surjOn (mem_univ v)
    let w : unitInterval := ⟨t,ht⟩
    have ht' : z (projection Γ (a.axis ((w:ℝ)*a.period))) = z x :=
      (hD w).trans (congrArg Subtype.val he)
    exact mem_iUnion.mpr ⟨0,_,⟨_,rfl⟩,hZinj ht'⟩

/-- With a point on each side of the circle, the actual connected
component of the inside point is exactly the inside part of the cut. -/
theorem singleton_cut_shore_iff_norm_lt_one
    (Γ : SurfaceGroup) (a : PSLAxis Γ) (z : OrbitSurface Γ → ℂ) (hz : Continuous z)
    (hs : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hNorm : ∀ x, x ∈ downstairsCut Γ (fun _ : Fin 1 => a) ↔ ‖z x‖ = 1)
    (xIn xOut : CutPoint Γ (fun _ : Fin 1 => a))
    (hIn : ‖z (projection Γ xIn.val)‖ < 1) (hOut : 1 < ‖z (projection Γ xOut.val)‖)
    (x : CutPoint Γ (fun _ : Fin 1 => a)) :
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    downstairsComponent Γ cut (ConnectedComponents.mk x) =
      downstairsComponent Γ cut (ConnectedComponents.mk xIn) ↔ ‖z (projection Γ x.val)‖ < 1 := by
  dsimp only
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let inside : Set (DownstairsPoint Γ cut) := {x | ‖z x.val‖ < 1}
  have hClosed : IsClopen inside := by
    have hOpen : IsOpen inside := isOpen_lt (hz.comp continuous_subtype_val).norm continuous_const
    have hExt : insideᶜ = {x : DownstairsPoint Γ cut | 1 < ‖z x.val‖} := by
      ext x
      change ¬ ‖z x.val‖ < 1 ↔ 1 < ‖z x.val‖
      exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (fun he => x.property ((hNorm x.val).mpr he.symm)),
        fun h => not_lt_of_ge h.le⟩
    exact ⟨isOpen_compl_iff.mp (hExt.symm ▸ isOpen_lt continuous_const (hz.comp continuous_subtype_val).norm),hOpen⟩
  have hSide {x y : DownstairsPoint Γ cut} (h : ConnectedComponents.mk x = ConnectedComponents.mk y) :
      x ∈ inside ↔ y ∈ inside :=
    ⟨fun hx => hClosed.connectedComponent_subset hx (ConnectedComponents.coe_eq_coe'.mp h.symm),
      fun hy => hClosed.connectedComponent_subset hy (ConnectedComponents.coe_eq_coe'.mp h)⟩
  let vertex (y : CutPoint Γ cut) : DownstairsVertex Γ cut :=
    ConnectedComponents.mk (projectCutPoint Γ cut y)
  have hNeither : projectCutPoint Γ cut xOut ∉ inside := not_lt_of_ge hOut.le
  have hDifferent : vertex xIn ≠ vertex xOut := fun h => hNeither ((hSide h).mp hIn)
  obtain ⟨u,v,hUV⟩ := singleton_waist_downstairs_cases Γ a hs
  have hCases (d : DownstairsVertex Γ cut) : d = vertex xIn ∨ d = vertex xOut := by
    rcases hUV (vertex xIn) with hS | hS
    · have hR : vertex xOut = v := (hUV (vertex xOut)).resolve_left (fun h => hDifferent (hS.trans h.symm))
      simpa only [←hS,←hR] using hUV d
    · have hR : vertex xOut = u := (hUV (vertex xOut)).resolve_right (fun h => hDifferent (hS.trans h.symm))
      simpa only [←hS,←hR,or_comm] using hUV d
  change vertex x = vertex xIn ↔ projectCutPoint Γ cut x ∈ inside
  exact ⟨fun h => (hSide h).mpr hIn,fun h =>
    (hCases (vertex x)).resolve_right (fun he => hNeither ((hSide he).mp h))⟩

end WP.V5.Local.BorderedSource
