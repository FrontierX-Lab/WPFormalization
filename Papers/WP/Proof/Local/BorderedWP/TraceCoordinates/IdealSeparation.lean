import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.DiskRayMarking
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ProjectiveTripleSign
import Math.Geometry.HyperbolicCayley

/-! Actual half-plane markings preserve the alternating pairing of ideal rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Metric Filter Function
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.Geometry.HyperbolicBoundary

private theorem marking_cannot_alternate
    (e : ℍ ≃ₜ ℍ) (g : Fin 4 → C(ℝ,ℍ)) (u v : Fin 4 → PlaneVector)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hdu : ∀ i j, i ≠ j → detPair (u i) (u j) ≠ 0)
    (hdv : detPair (v 0) (v 1) ≠ 0)
    (hU : ∀ i, Tendsto (fun t => cayley (g i t)) atTop (𝓝 (projectiveCirclePoint (u i))))
    (hV : ∀ i (P : SL(2,ℝ)),
      Tendsto (fun t => cayley (P • e (g i t))) atTop (𝓝 (projectiveCirclePoint (P.val.mulVec (v i)))))
    (hS : 0 < lineSeparation (u 0) (u 1) (u 2) (u 3)) :
    ¬ lineSeparation (v 0) (v 1) (v 2) (v 3) < 0 := by
  intro hAlt
  let P := separationFrame (v 0) (v 1) hdv
  let E : OpenRayDisk ≃ₜ OpenRayDisk :=
    ((cayleyHomeomorph.symm.trans e).trans (Homeomorph.smul P)).trans cayleyHomeomorph
  let p (i : Fin 4) := projectiveCirclePoint (u i)
  let q (i : Fin 4) := projectiveCirclePoint (P.val.mulVec (v i))
  let f (i : Fin 4) : C(ℝ,ℂ) := ⟨fun t => cayley (g i t), continuous_cayley.comp (g i).continuous⟩
  let F (i : Fin 4) : C(ℝ,ℂ) := ⟨fun t => cayley (P • e (g i t)), continuous_cayley.comp
    ((Homeomorph.smul P).continuous.comp (e.continuous.comp (g i).continuous))⟩
  have hp : ∀ i, ‖p i‖ = 1 := fun i => projectiveCirclePoint_norm (hu i)
  have hq : ∀ i, ‖q i‖ = 1 := fun i => projectiveCirclePoint_norm (mulVec_ne_zero P (hv i))
  have hpInj : Injective p := by
    intro i j h
    by_contra he
    exact (projectiveCirclePoint_ne_of_detPair (hdu i j he)) h
  have hF (i : Fin 4) (t : ℝ) : F i t = diskMarkingPoint E (f i t) := by
    have hMem : f i t ∈ OpenRayDisk := mem_ball_zero_iff.mpr (cayley_norm_lt_one (g i t))
    rw [diskMarkingPoint,dif_pos hMem]
    change cayley (P • e (g i t)) = (cayleyHomeomorph (P • e
      (cayleyHomeomorph.symm (cayleyHomeomorph (g i t))))).val
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hpS := projective_same_side_positive (u 0) (u 1) (u 2) (u 3)
    (hu 0) (hu 1) (hu 2) (hu 3) (hdu 0 1 (by decide)) (hdu 0 2 (by decide))
    (hdu 0 3 (by decide)) (hdu 1 2 (by decide)) (hdu 1 3 (by decide)) hS
  have hNo := marked_disk_rays_not_alternating E f F p q hp hq hpInj hU (fun i => hV i P)
    (fun i t => cayley_norm_lt_one (g i t)) hF hpS
    (separationFrame_point_left _ _ _) (separationFrame_point_right _ _ _)
  exact hNo ((separationFrame_alternating _ _ _ _ hdv (hv 2) (hv 3)).mpr hAlt)

/-- Periodic paths and the actual marking carry the same alternating pairing
from the original projective eigenlines to their marked projective eigenlines. -/
theorem ideal_pairing_negative_of_marking
    (e : ℍ ≃ₜ ℍ) (g : Fin 4 → C(ℝ,ℍ)) (u v : Fin 4 → PlaneVector)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (hdu : ∀ i j, i ≠ j → detPair (u i) (u j) ≠ 0)
    (hdv : ∀ i j, i ≠ j → detPair (v i) (v j) ≠ 0)
    (hU : ∀ i, Tendsto (fun t => cayley (g i t)) atTop (𝓝 (projectiveCirclePoint (u i))))
    (hV : ∀ i (P : SL(2,ℝ)),
      Tendsto (fun t => cayley (P • e (g i t))) atTop (𝓝 (projectiveCirclePoint (P.val.mulVec (v i)))))
    (hS : lineSeparation (u 0) (u 1) (u 2) (u 3) < 0) :
    lineSeparation (v 0) (v 1) (v 2) (v 3) < 0 := by
  have hOther := other_pairings_positive _ _ _ _ hS
  rcases some_pairing_negative (v 0) (v 1) (v 2) (v 3) (hdv 0 1 (by decide))
    (hdv 0 2 (by decide)) (hdv 0 3 (by decide)) (hdv 1 2 (by decide)) (hdv 1 3 (by decide))
    (hdv 2 3 (by decide)) with h | h | h
  · exact h
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have he := marking_cannot_alternate e (g ∘ σ) (u ∘ σ) (v ∘ σ)
      (fun i => hu (σ i)) (fun i => hv (σ i)) (fun i j hij => hdu _ _ (σ.injective.ne hij))
      (hdv 0 2 (by decide)) (fun i => hU (σ i)) (fun i P => hV (σ i) P) hOther.1
    exact (he h).elim
  · let σ : Equiv.Perm (Fin 4) := (Equiv.swap 2 3).trans (Equiv.swap 1 2)
    have hσ0 : σ 0 = 0 := by decide
    have hσ1 : σ 1 = 2 := by decide
    have hσ2 : σ 2 = 3 := by decide
    have hσ3 : σ 3 = 1 := by decide
    let τ : Equiv.Perm (Fin 4) := σ.symm
    have hτ0 : τ 0 = 0 := by decide
    have hτ1 : τ 1 = 3 := by decide
    have hτ2 : τ 2 = 1 := by decide
    have hτ3 : τ 3 = 2 := by decide
    have he := marking_cannot_alternate e (g ∘ τ) (u ∘ τ) (v ∘ τ)
      (fun i => hu (τ i)) (fun i => hv (τ i)) (fun i j hij => hdu _ _ (τ.injective.ne hij))
      (by simpa only [Function.comp_apply,hτ0,hτ1] using hdv 0 3 (by decide))
      (fun i => hU (τ i)) (fun i P => hV (τ i) P)
      (by simpa only [Function.comp_apply,hτ0,hτ1,hτ2,hτ3] using hOther.2)
    exact (he (by simpa only [Function.comp_apply,hτ0,hτ1,hτ2,hτ3] using h)).elim

#print axioms ideal_pairing_negative_of_marking

end WP.V5.Local.BorderedWP.TraceCoordinates
