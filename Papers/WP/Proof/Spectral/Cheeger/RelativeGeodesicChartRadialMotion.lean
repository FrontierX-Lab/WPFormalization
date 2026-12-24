import Papers.WP.Proof.Spectral.Cheeger.CompactRadialCompression
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Transfer compactly supported smooth planar motions through genuine charts. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace WP.Spectral.RelativeGeodesic

/-- A smooth motion with a fixed compact support in the chart target
extends by the identity, with exactly the original smooth ambient and
inverse regularity on the manifold. -/
theorem exists_supported_chart_motion
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (e : PartialEquiv X ℂ) (hOpen : IsOpen e.source)
    (hSmoothChart : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e x)
    (hSmoothInvChart : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e.symm z)
    (F : ℝ → ℂ ≃ₜ ℂ) (hFzero : F 0 = Homeomorph.refl _)
    (hFSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => F p.1 p.2))
    (hFInvSmooth : ∀ t, ContDiff ℝ (⊤ : ℕ∞) ((F t).symm : ℂ → ℂ))
    (B : Set ℂ) (hB : IsCompact B) (hBSub : B ⊆ e.target)
    (hFouter : ∀ t z, z ∉ B → F t z = z) :
    ∃ (A : ℝ → X ≃ₜ X) (K : Set X),
      A 0 = Homeomorph.refl _ ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
        (fun p : ℝ × X => A p.1 p.2) ∧
      (∀ t, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (A t).symm) ∧
      IsCompact K ∧ K ⊆ e.source ∧ (∀ t x, x ∉ K → A t x = x) ∧
      ∀ t x, x ∈ e.source → A t x = e.symm (F t (e x)) := by
  classical
  let K := e.symm '' B
  have hKCompact : IsCompact K := hB.image_of_continuousOn
    (fun z hz => (hSmoothInvChart z (hBSub hz)).continuousAt.continuousWithinAt)
  have hKSub : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hBSub hz)
  have hFmem (t : ℝ) (z : ℂ) : F t z ∈ e.target ↔ z ∈ e.target := by
    constructor
    · intro hz
      by_contra h
      exact h ((hFouter t z (fun hBz => h (hBSub hBz))) ▸ hz)
    · intro hz
      by_contra h
      have hFixed := hFouter t (F t z) (fun hBz => h (hBSub hBz))
      have hEqual : F t z = z := (F t).injective hFixed
      exact h (hEqual.symm ▸ hz)
  have hGmem (t : ℝ) (z : ℂ) (hz : z ∈ e.target) : (F t).symm z ∈ e.target := by
    apply (hFmem t ((F t).symm z)).mp
    simpa only [Homeomorph.apply_symm_apply] using hz
  let f (t : ℝ) (x : X) :=
    if x ∈ e.source then e.symm (F t (e x)) else x
  let g (t : ℝ) (x : X) :=
    if x ∈ e.source then e.symm ((F t).symm (e x)) else x
  have hFapply (t : ℝ) (x : X) (hx : x ∈ e.source) :
      f t x = e.symm (F t (e x)) := ite_eq_left hx
  have hGapply (t : ℝ) (x : X) (hx : x ∈ e.source) :
      g t x = e.symm ((F t).symm (e x)) := ite_eq_left hx
  have hLeft (t : ℝ) : Function.LeftInverse (g t) (f t) := by
    intro x
    by_cases hx : x ∈ e.source
    · have hy := (hFmem t (e x)).mpr (e.map_source hx)
      rw [hFapply t x hx, hGapply t _ (e.map_target hy), e.right_inv hy,
        (F t).symm_apply_apply, e.left_inv hx]
    · simp [f, g, hx]
  have hRight (t : ℝ) : Function.RightInverse (g t) (f t) := by
    intro x
    by_cases hx : x ∈ e.source
    · have hy := hGmem t _ (e.map_source hx)
      rw [hGapply t x hx, hFapply t _ (e.map_target hy), e.right_inv hy,
        (F t).apply_symm_apply, e.left_inv hx]
    · simp [f, g, hx]
  have hFix (t : ℝ) (x : X) (hx : x ∉ K) : f t x = x := by
    by_cases hs : x ∈ e.source
    · have hOutside : e x ∉ B := fun h => hx ⟨e x, h, e.left_inv hs⟩
      rw [hFapply t x hs, hFouter t _ hOutside, e.left_inv hs]
    · exact ite_eq_right hs
  have hFixInv (t : ℝ) (x : X) (hx : x ∉ K) : g t x = x :=
    (congrArg (g t) (hFix t x hx)).symm.trans (hLeft t x)
  have hSmooth : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (fun p : ℝ × X => f p.1 p.2) := by
    intro p
    by_cases hp : p.2 ∈ e.source
    · have hCoord : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ)))
          ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) (⊤ : ℕ∞)
          (fun a : ℝ × X => (a.1, e a.2)) p :=
        contMDiffAt_fst.prodMk ((hSmoothChart p.2 hp).comp p contMDiffAt_snd)
      have hFl : ContMDiffAt ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
          (fun a : ℝ × ℂ => F a.1 a.2) (p.1, e p.2) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hFSmooth.contMDiff.contMDiffAt
      have hM := (hSmoothInvChart _ ((hFmem p.1 _).mpr (e.map_source hp))).comp p (hFl.comp p hCoord)
      apply hM.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt (hOpen.mem_nhds hp)] with a ha
      exact hFapply a.1 a.2 ha
    · have hp' : p.2 ∉ K := fun h => hp (hKSub h)
      apply contMDiffAt_snd.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt (hKCompact.isClosed.isOpen_compl.mem_nhds hp')] with a ha
      exact hFix a.1 a.2 ha
  have hSmoothInv (t : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (g t) := by
    intro x
    by_cases hx : x ∈ e.source
    · have hM := (hSmoothInvChart _ (hGmem t _ (e.map_source hx))).comp x
        (((hFInvSmooth t).contMDiff.contMDiffAt).comp x (hSmoothChart x hx))
      apply hM.congr_of_eventuallyEq
      filter_upwards [hOpen.mem_nhds hx] with y hy
      exact hGapply t y hy
    · have hx' : x ∉ K := fun h => hx (hKSub h)
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [hKCompact.isClosed.isOpen_compl.mem_nhds hx'] with y hy
      exact hFixInv t y hy
  let A (t : ℝ) : X ≃ₜ X := {
      toFun := f t
      invFun := g t
      left_inv := hLeft t
      right_inv := hRight t
      continuous_toFun := hSmooth.continuous.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := (hSmoothInv t).continuous }
  have hStart : A 0 = Homeomorph.refl _ := by
    ext x
    change f 0 x = x
    by_cases hx : x ∈ e.source
    · simp only [hFapply 0 x hx, hFzero, Homeomorph.refl_apply, id_eq, e.left_inv hx]
    · exact ite_eq_right hx
  exact ⟨A, K, hStart, hSmooth, hSmoothInv, hKCompact, hKSub, hFix, hFapply⟩

/-- A smooth chart with disk target transfers the radial motion into the
original manifold with compact support inside its open source. -/
theorem exists_chart_radial_motion
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (e : PartialEquiv X ℂ) {inner outer radius scale : ℝ}
    (hInner : 0 < inner) (hRadii : inner < outer) (hOuter : outer < radius)
    (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hOpen : IsOpen e.source) (hTarget : e.target = ball (0 : ℂ) radius)
    (hSmoothChart : ∀ x ∈ e.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e x)
    (hSmoothInvChart : ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e.symm z) :
    ∃ (A : ℝ → X ≃ₜ X) (F : ℝ → ℂ ≃ₜ ℂ) (K : Set X),
      A 0 = Homeomorph.refl _ ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
        (fun p : ℝ × X => A p.1 p.2) ∧
      (∀ t, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (A t).symm) ∧
      IsCompact K ∧ K ⊆ e.source ∧ (∀ t x, x ∉ K → A t x = x) ∧
      F 0 = Homeomorph.refl _ ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => F p.1 p.2) ∧
      (∀ t z, ‖F t z‖ ≤ ‖z‖) ∧
      (∀ t z, ‖z‖ ≤ inner → F t z =
        (1 - (1 - scale) * Real.smoothTransition t) • z) ∧
      ∀ t x, x ∈ e.source → A t x = e.symm (F t (e x)) := by
  classical
  obtain ⟨F, hFzero, hFSmooth, hFInvSmooth, hFouter, hFshrink, hFinner⟩ :=
    exists_smooth_radial_compression hInner hRadii hScale hScaleLe
  have hBSub : closedBall (0 : ℂ) outer ⊆ e.target := by
    rw [hTarget]
    exact closedBall_subset_ball hOuter
  have hFixed (t : ℝ) (z : ℂ) (hz : z ∉ closedBall (0 : ℂ) outer) : F t z = z := by
    apply hFouter t z
    by_contra! h
    exact hz (mem_closedBall.mpr (by simpa only [dist_zero_right] using h.le))
  obtain ⟨A, K, hStart, hSmooth, hSmoothInv, hKCompact, hKSub, hFix, hFapply⟩ :=
    exists_supported_chart_motion e hOpen hSmoothChart hSmoothInvChart F hFzero hFSmooth
      hFInvSmooth (closedBall 0 outer) (isCompact_closedBall _ _) hBSub hFixed
  exact ⟨A, F, K, hStart, hSmooth, hSmoothInv, hKCompact, hKSub, hFix, hFzero, hFSmooth,
    hFshrink, hFinner, hFapply⟩

end WP.Spectral.RelativeGeodesic
