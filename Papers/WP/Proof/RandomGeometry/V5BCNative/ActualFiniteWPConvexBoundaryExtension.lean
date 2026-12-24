import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPRadiusBoundaryExtension
import Mathlib.Analysis.Convex.GaugeRescale

/-! An actual convex tile homeomorphism with its prescribed boundary and a fixed interior germ. -/

noncomputable section

open Set Metric Filter _root_.Topology

namespace WP.V5.Brownian.BC.Geometry.ActualFiniteWPRadiusBoundaryExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def radialCutoff (r : ℝ) : ℝ := max 0 (2 * r - 1)

private lemma continuous_radialCutoff : Continuous radialCutoff :=
  continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const)

private lemma radialCutoff_one : radialCutoff 1 = 1 := by norm_num [radialCutoff]

private lemma radialCutoff_eq_zero {r : ℝ} (hr : r < 1 / 2) : radialCutoff r = 0 := by
  unfold radialCutoff
  rw [max_eq_left (by linarith)]

omit [NormedSpace ℝ E] in
private lemma mem_preimage_of_image_eq {e : E ≃ₜ E} {s t : Set E} (h : e '' s = t) (x : E) :
    x ∈ s ↔ e x ∈ t := by
  rw [← h]
  exact ⟨fun hx => ⟨x,hx,rfl⟩, fun ⟨y,hy,he⟩ => (e.injective he) ▸ hy⟩

/-- A continuous boundary family starting at the identity extends to the actual closed convex
region. Its endpoint agrees on the frontier and is the identity near an interior point. -/
theorem exists_convex_tile_boundary_extension {s : Set E}
    (hClosed : IsClosed s) (hConvex : Convex ℝ s) (hInt : (interior s).Nonempty)
    (hBound : Bornology.IsBounded s)
    (H : ℝ → frontier s ≃ₜ frontier s)
    (hH : Continuous fun z : frontier s × ℝ => H z.2 z.1)
    (hHinv : Continuous fun z : frontier s × ℝ => (H z.2).symm z.1)
    (hZero : H 0 = Homeomorph.refl (frontier s)) :
    ∃ F : E ≃ₜ E, F '' s = s ∧
      (∀ q : frontier s, F q.val = (H 1 q).val) ∧
      ∃ p ∈ interior s, F =ᶠ[𝓝 p] id := by
  obtain ⟨A,hAint,hAball,hAfront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hConvex hInt hBound
  rw [hClosed.closure_eq] at hAball
  let B : frontier s ≃ₜ sphere (0 : E) 1 :=
    A.subtype (mem_preimage_of_image_eq hAfront)
  let K (r : ℝ) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    B.symm.trans ((H (radialCutoff r)).trans B)
  have hK : Continuous fun z : sphere (0 : E) 1 × ℝ => K z.2 z.1 := by
    have h := B.continuous.comp (hH.comp
      ((B.symm.continuous.comp continuous_fst).prodMk
        (continuous_radialCutoff.comp continuous_snd)))
    exact h
  have hKinv : Continuous fun z : sphere (0 : E) 1 × ℝ => (K z.2).symm z.1 := by
    have h := B.continuous.comp (hHinv.comp
      ((B.symm.continuous.comp continuous_fst).prodMk
        (continuous_radialCutoff.comp continuous_snd)))
    exact h
  let U := radiusFamilyHomeomorph K hK hKinv
  let F := A.trans (U.trans A.symm)
  have hUball (x : E) : x ∈ closedBall (0 : E) 1 ↔ U x ∈ closedBall (0 : E) 1 :=
    by
      rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff]
      rw [radiusFamilyHomeomorph_norm]
  have hFmem (x : E) : x ∈ s ↔ F x ∈ s := by
    rw [mem_preimage_of_image_eq hAball x, mem_preimage_of_image_eq hAball (F x)]
    change A x ∈ _ ↔ A (A.symm (U (A x))) ∈ _
    rw [A.apply_symm_apply]
    exact hUball (A x)
  refine ⟨F,?_ ,?_, A.symm 0,?_,?_⟩
  · apply Set.ext
    intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hFmem x).mp hx
    · intro hy
      exact ⟨F.symm y,(hFmem _).mpr (by rwa [F.apply_symm_apply]),F.apply_symm_apply y⟩
  · intro q
    have hr := radiusFamilyClosedBall_sphere K hK hKinv (B q)
    change U (A q.val) = (K 1 (B q)).val at hr
    have hB : (K 1 (B q)).val = A (H 1 q).val := by
      change (B (H (radialCutoff 1) (B.symm (B q)))).val = _
      rw [B.symm_apply_apply,radialCutoff_one]
      rfl
    change A.symm (U (A q.val)) = _
    rw [hr,hB,A.symm_apply_apply]
  · apply (mem_preimage_of_image_eq hAint _).mpr
    rw [A.apply_symm_apply]
    exact mem_ball_self zero_lt_one
  · have hN : ∀ᶠ x in 𝓝 (A.symm (0 : E)), ‖A x‖ < 1 / 2 := by
      have h := (A.continuous.continuousAt (x := A.symm (0 : E))).norm
      apply h.eventually_lt continuousAt_const
      rw [A.apply_symm_apply,norm_zero]
      norm_num
    filter_upwards [hN] with x hx
    have hId : K ‖A x‖ = Homeomorph.refl _ := by
      apply Homeomorph.ext
      intro z
      change B (H (radialCutoff ‖A x‖) (B.symm z)) = z
      rw [radialCutoff_eq_zero hx,hZero,Homeomorph.refl_apply,id_eq,B.apply_symm_apply]
    change A.symm (U (A x)) = x
    rw [radiusFamilyHomeomorph_eq_of_eq_at_norm K hK hKinv hId,A.symm_apply_apply]

end WP.V5.Brownian.BC.Geometry.ActualFiniteWPRadiusBoundaryExtension
