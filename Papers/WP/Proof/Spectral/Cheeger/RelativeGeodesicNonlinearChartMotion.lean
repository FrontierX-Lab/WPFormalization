import Papers.WP.Proof.Spectral.Cheeger.CompactGraphReturnElimination
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicChartGraphMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion

/-! Smooth chart motions and graph slides in a nonlinear actual cut
chart, with the original covering lift. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- Conjugating a compactly supported smooth Euclidean motion by a
nonlinear chart produces the corresponding actual cut motion, with
its exact effect on the original covering lift. -/
theorem exists_actual_cut_chart_motion_with_cover
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (χ : OpenPartialHomeomorph ℂ ℂ) (hχSource : χ.source = ((↑) : ℍ → ℂ) '' Ω)
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ ∞ χ z)
    (hχInv : ∀ z ∈ χ.target, ContDiffAt ℝ ∞ χ.symm z)
    (F : ℝ → ℂ ≃ₜ ℂ) (hFZero : F 0 = Homeomorph.refl ℂ)
    (hFJoint : ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2))
    (hFInv : ∀ t, ContDiff ℝ ∞ ((F t).symm : ℂ → ℂ))
    (S : Set ℂ) (hS : IsCompact S) (hSTarget : S ⊆ χ.target)
    (hFOut : ∀ t z, z ∉ S → F t z = z)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' Ω)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' Ω → A.map t x = x) ∧
      (∀ (t : unitInterval) z, z ∈ Ω →
        A.coverLift (t, z) = UpperHalfPlane.ofComplex (χ.symm (F t.val (χ (z : ℂ))))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  classical
  let π := OrbitSurface.projection Γ
  obtain ⟨e, heSource, heTarget, heInverse, heSmooth, heInvSmooth⟩ :=
    OrbitSurface.exists_smooth_openProjection_chart Γ Ω hΩ hInj
  let E := e.trans' χ (heTarget.trans hχSource.symm)
  have hESource : E.source = π '' Ω := heSource
  have hETarget : E.target = χ.target := rfl
  have hEMap (x : OrbitSurface Γ) : E x = χ (e x) := rfl
  have hEInv (z : ℂ) : E.symm z = e.symm (χ.symm z) := rfl
  have hEForward (x : OrbitSurface Γ) (hx : x ∈ E.source) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E x := by
    have hx₀ : x ∈ e.source := hx
    have hx₁ : e x ∈ χ.source := (heTarget.trans hχSource.symm) ▸ e.map_source hx₀
    exact (hχ _ hx₁).contMDiffAt.comp x (heSmooth x hx₀)
  have hEBackward (z : ℂ) (hz : z ∈ E.target) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ E.symm z := by
    have hz₀ : z ∈ χ.target := hz
    have hz₁ : χ.symm z ∈ e.target := (hχSource.trans heTarget.symm) ▸ χ.map_target hz₀
    exact (heInvSmooth _ hz₁).comp z (hχInv z hz₀).contMDiffAt
  have hFIn (t : ℝ) (z : ℂ) (hz : z ∈ χ.target) : F t z ∈ χ.target := by
    by_contra hn
    have hId : F t (F t z) = F t z := hFOut t _ (fun hh => hn (hSTarget hh))
    have hEq : F t z = z := (F t).injective hId
    exact hn (hEq.symm ▸ hz)
  obtain ⟨A, K, hStart, hSmooth, hInv, hK, hKSub, hFix, hA⟩ :=
    exists_supported_chart_motion E.toPartialEquiv E.open_source hEForward hEBackward
      F hFZero hFJoint hFInv S hS (hETarget.symm ▸ hSTarget) hFOut
  let M : CompactCutIsotopy Γ C :=
    ⟨A, hStart, hSmooth, hInv, ⟨K, hK, hKSub.trans (hESource.symm ▸ hInside), hFix⟩⟩
  have hMFix (t : ℝ) (x : OrbitSurface Γ) (hx : x ∉ π '' Ω) : M.map t x = x :=
    hFix t x (fun hh => hx (hESource ▸ hKSub hh))
  refine ⟨M, hMFix, ?_, ?_⟩
  · intro t z hz
    have hzC : (z : ℂ) ∈ χ.source := hχSource.symm ▸ mem_image_of_mem _ hz
    have hzE : (z : ℂ) ∈ e.target := heTarget.symm ▸ mem_image_of_mem _ hz
    have hEProj : E (π z) = χ (z : ℂ) := by
      have hzProj : e.symm (z : ℂ) = π z := by rw [heInverse, UpperHalfPlane.ofComplex_apply]
      rw [hEMap, ← hzProj, e.right_inv hzE]
    let w (u : unitInterval) := F u.val (χ (z : ℂ))
    have hw (u : unitInterval) : w u ∈ χ.target := hFIn u.val _ (χ.map_source hzC)
    let p (u : unitInterval) := UpperHalfPlane.ofComplex (χ.symm (w u))
    have hpVal (u : unitInterval) : (p u : ℂ) = χ.symm (w u) := by
      obtain ⟨x, hx, he⟩ := hχSource ▸ χ.map_target (hw u)
      change (UpperHalfPlane.ofComplex (χ.symm (w u)) : ℂ) = _
      rw [← he, UpperHalfPlane.ofComplex_apply]
    have hwC : Continuous w := hFJoint.continuous.comp (continuous_subtype_val.prodMk continuous_const)
    have hpCComplex : Continuous (fun u => χ.symm (w u)) := by
      rw [← continuousOn_univ]
      exact χ.symm.continuousOn.comp hwC.continuousOn (fun u _ => hw u)
    have hpC : Continuous p := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      (hpCComplex.congr fun u => (hpVal u).symm)
    have hp0 : p 0 = z := by
      change UpperHalfPlane.ofComplex (χ.symm (F (0 : unitInterval).val (χ (z : ℂ)))) = _
      rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, hFZero, Homeomorph.refl_apply, id_eq,
        χ.left_inv hzC, UpperHalfPlane.ofComplex_apply]
    have hProj : π ∘ (fun u : unitInterval => M.coverLift (u, z)) = π ∘ p := by
      funext u
      change OrbitSurface.projection Γ (M.coverLift (u, z)) = π (p u)
      rw [M.coverLift_projected]
      change A u.val (π z) = π (p u)
      rw [hA u.val _ (hESource.symm ▸ mem_image_of_mem π hz)]
      change E.symm (F u.val (E (π z))) = π (p u)
      rw [hEProj, hEInv, heInverse]
    have hEq := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (M.coverLift.continuous.comp (continuous_id.prodMk continuous_const)) hpC hProj 0
      ((M.coverLift_zero z).trans hp0.symm)
    have hEq' : M.coverLift (t, z) = p t := congrFun hEq t
    exact hEq'
  · intro t z hz
    exact M.coverLift_eq_self_of_projected_fixed z
      (fun u => hMFix u.val _ (disjoint_left.mp hFixed (mem_image_of_mem _ hz))) t

/-- Slide two graphs in the chosen nonlinear coordinates of one true
sheet. This is applicable to the tubular coordinates of a regular
original lifted arc. -/
theorem exists_actual_cut_nonlinear_graphSlide_with_cover
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (χ : OpenPartialHomeomorph ℂ ℂ) (hχSource : χ.source = ((↑) : ℍ → ℂ) '' Ω)
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ ∞ χ z)
    (hχInv : ∀ z ∈ χ.target, ContDiffAt ℝ ∞ χ.symm z)
    (Q : ℂ ≃L[ℝ] ℝ × ℝ) {a b : ℝ} (f g : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hAgree : EqOn f g (Ioo a b)ᶜ)
    (hTrack : Q.symm '' graphSlideTrack a b f g ⊆ χ.target)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' Ω)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' Ω → A.map t x = x) ∧
      (∀ (t : unitInterval) x, x ∈ Icc a b →
        A.coverLift (t, UpperHalfPlane.ofComplex (χ.symm (Q.symm (x, f x)))) =
          UpperHalfPlane.ofComplex (χ.symm (Q.symm (x, f x + Real.smoothTransition t.val * (g x - f x))))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  let U := Q.symm ⁻¹' χ.target
  have hU : IsOpen U := χ.open_target.preimage Q.symm.continuous
  have hIn : graphSlideTrack a b f g ⊆ U := image_subset_iff.mp hTrack
  obtain ⟨G, S, hGzero, hGSmooth, hGInv, hS, hSSub, hGFix, hGGraph⟩ :=
    exists_supported_smooth_graphSlide f g hf hg hAgree U hU hIn
  let E := Q.toHomeomorph
  let F (t : ℝ) : ℂ ≃ₜ ℂ := (E.trans (G t)).trans E.symm
  have hFzero : F 0 = Homeomorph.refl _ := by
    rw [show F 0 = (E.trans (G 0)).trans E.symm from rfl, hGzero]
    ext z
    simp
  have hFSmooth : ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) :=
    Q.symm.contDiff.comp (hGSmooth.comp (contDiff_fst.prodMk (Q.contDiff.comp contDiff_snd)))
  have hFInv (t : ℝ) : ContDiff ℝ ∞ ((F t).symm : ℂ → ℂ) :=
    Q.symm.contDiff.comp ((hGInv t).comp Q.contDiff)
  let B := Q.symm '' S
  have hB : IsCompact B := hS.image Q.symm.continuous
  have hBSub : B ⊆ χ.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact hSSub hp
  have hFFix (t : ℝ) (z : ℂ) (hz : z ∉ B) : F t z = z := by
    have hOutside : Q z ∉ S := fun h => hz ⟨Q z, h, Q.symm_apply_apply z⟩
    change Q.symm (G t (Q z)) = z
    rw [hGFix t _ hOutside, Q.symm_apply_apply]
  obtain ⟨A, hOutside, hA, hFixed⟩ :=
    exists_actual_cut_chart_motion_with_cover Ω hΩ hInj hInside χ hχSource hχ hχInv
      F hFzero hFSmooth hFInv B hB hBSub hFFix fixed hFixed
  refine ⟨A, hOutside, ?_, hFixed⟩
  intro t x hx
  let w := Q.symm (x, f x)
  have hw : w ∈ χ.target := hIn ⟨(x, 0), ⟨hx, ⟨le_rfl, zero_le_one⟩⟩, by simp⟩
  have hw' : χ.symm w ∈ ((↑) : ℍ → ℂ) '' Ω := hχSource ▸ χ.map_target hw
  obtain ⟨z, hz, hEq⟩ := hw'
  have hPre : UpperHalfPlane.ofComplex (χ.symm w) = z := by
    rw [← hEq, UpperHalfPlane.ofComplex_apply]
  have hEval : F t.val w = Q.symm (x, f x + Real.smoothTransition t.val * (g x - f x)) := by
    change Q.symm (G t.val (Q (Q.symm (x, f x)))) = _
    rw [Q.apply_symm_apply, hGGraph]
  change A.coverLift (t, UpperHalfPlane.ofComplex (χ.symm w)) = _
  rw [hPre, hA t _ hz, hEq, χ.right_inv hw, hEval]

/-- A return represented in nonlinear coordinates can be slid past
the rail, with its two old intersections removed and the prescribed
original lifted fixed points retained throughout the motion. -/
theorem exists_actual_cut_nonlinear_graphSlide_removing_graph_return
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (χ : OpenPartialHomeomorph ℂ ℂ) (hχSource : χ.source = ((↑) : ℍ → ℂ) '' Ω)
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ ∞ χ z)
    (hχInv : ∀ z ∈ χ.target, ContDiffAt ℝ ∞ χ.symm z)
    (Q : ℂ ≃L[ℝ] ℝ × ℝ) {a u v b : ℝ} (hau : a < u) (huv : u < v) (hvb : v < b)
    (f rail : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hRail : ContDiff ℝ ∞ rail)
    (hU : f u = rail u) (hV : f v = rail v)
    (hBetween : ∀ x ∈ Ioo u v, rail x < f x)
    (hBeforeAfter : ∀ x ∈ Icc a b, x ∉ Icc u v → f x < rail x)
    (hTrack : Q.symm '' graphSlideTrack a b f rail ⊆ χ.target)
    (fixed : Set ℍ)
    (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' Ω)) :
    ∃ (g : ℝ → ℝ) (A : CompactCutIsotopy Γ C),
      ContDiff ℝ ∞ g ∧ EqOn f g (Ioo a b)ᶜ ∧
      (∀ x ∈ Icc a b, f x = rail x ↔ x = u ∨ x = v) ∧
      (∀ x ∈ Icc a b, g x < rail x) ∧
      (∀ t x, x ∉ OrbitSurface.projection Γ '' Ω → A.map t x = x) ∧
      (∀ (t : unitInterval) x, x ∈ Icc a b →
        A.coverLift (t, UpperHalfPlane.ofComplex (χ.symm (Q.symm (x, f x)))) =
          UpperHalfPlane.ofComplex (χ.symm (Q.symm (x, f x + Real.smoothTransition t.val * (g x - f x))))) ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        A.coverLift (1, UpperHalfPlane.ofComplex (χ.symm (Q.symm (x, f x)))) ≠
          UpperHalfPlane.ofComplex (χ.symm (Q.symm (y, rail y)))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  let O := Q.symm ⁻¹' χ.target
  have hO : IsOpen O := χ.open_target.preimage Q.symm.continuous
  obtain ⟨g, hg, hAgree, hOld, hNew, hG⟩ := exists_smooth_graph_removing_two_return_crossings
    hau huv hvb f rail hf hRail hU hV hBetween hBeforeAfter O hO (image_subset_iff.mp hTrack)
  obtain ⟨A, hOutside, hMove, hKeep⟩ := exists_actual_cut_nonlinear_graphSlide_with_cover
    Ω hΩ hInj hInside χ hχSource hχ hχInv Q f g hf hg hAgree (image_subset_iff.mpr hG) fixed hFixed
  refine ⟨g, A, hg, hAgree, hOld, hNew, hOutside, hMove, ?_, hKeep⟩
  intro x hx y hy he
  have hGraphPoint (x : ℝ) (hx : x ∈ Icc a b) {k : ℝ → ℝ}
      (hk : Q.symm '' graphSlideTrack a b f k ⊆ χ.target) :
      Q.symm (x, k x) ∈ χ.target := by
    apply hk
    refine ⟨(x, k x), ⟨(x, 1), ⟨hx, ⟨zero_le_one, le_rfl⟩⟩, ?_⟩, rfl⟩
    change (x, f x + 1 * (k x - f x)) = _
    rw [show f x + 1 * (k x - f x) = k x by ring]
  have hRealPoint (w : ℂ) (hw : w ∈ χ.target) :
      ((UpperHalfPlane.ofComplex (χ.symm w) : ℍ) : ℂ) = χ.symm w := by
    obtain ⟨z, _, hz⟩ := hχSource ▸ χ.map_target hw
    rw [← hz, UpperHalfPlane.ofComplex_apply]
  rw [hMove 1 x hx, show ((1 : unitInterval) : ℝ) = 1 from rfl, Real.smoothTransition.one,
    one_mul, show f x + (g x - f x) = g x by ring] at he
  have hGx := hGraphPoint x hx (image_subset_iff.mpr hG)
  have hRailY := hGraphPoint y hy hTrack
  have hComplex := congrArg ((↑) : ℍ → ℂ) he
  rw [hRealPoint _ hGx, hRealPoint _ hRailY] at hComplex
  have hCoordinates := congrArg χ hComplex
  rw [χ.right_inv hGx, χ.right_inv hRailY] at hCoordinates
  have hPair := Q.symm.injective hCoordinates
  have hxy : x = y := congrArg Prod.fst hPair
  have hValue : g x = rail y := congrArg Prod.snd hPair
  exact (hNew x hx).ne (hValue.trans (congrArg rail hxy).symm)

end WP.Spectral.RelativeGeodesic
