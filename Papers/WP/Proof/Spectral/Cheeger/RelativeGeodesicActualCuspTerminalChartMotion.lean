import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothChartTerminalMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspSecantChart

/-! Place the actual lifted cusp arc and complete its original parabolic period. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

/-- In the physical cusp frame, the same relative support places the entire
tracked short arc on the specified actual horocycle. -/
theorem exists_actual_cut_motion_to_cusp_horocycle_separated_sheet
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (U W D : Set ℍ) (hU : IsOpen U) (hW : IsOpen W) (hD : IsOpen D) (hDW : D ⊆ W) (hWU : W ⊆ U)
    (hInj : InjOn (OrbitSurface.projection Γ) U)
    (hInside : OrbitSurface.projection Γ '' U ⊆ interior (imageDomain Γ C))
    (P : SL(2, ℝ)) (flip : Bool)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    {A a l c u v d r b B : ℝ}
    (hAa : A<a) (hal : a<l) (hlc : l<c) (hcu : c<u) (huv : u<v) (hvd : v<d)
    (hdr : d<r) (hrb : r<b) (hbB : b<B)
    (hSimple : InjOn q (Icc A B)) (hReg : ∀ x ∈ Icc A B, deriv (fun y => (q y : ℂ)) x ≠ 0)
    (hOldU : q '' Icc A B ⊆ U) (hOldW : q '' Icc a b ⊆ W) (hOldD : q '' Icc c d ⊆ D)
    (hRemote : q '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W))
    (level : ℝ) :
    let e := originalCuspSecantChart P flip
    let f := e ∘ q
    (∀ x ∈ Icc A u, (f x).im = level) → (∀ x ∈ Icc v B, (f x).im = level) →
    (∀ x ∈ Ioo u v, level < (f x).im) → (f A).re < (f u).re → (f u).re < (f v).re → (f v).re < (f B).re →
    segment ℝ (f v) (f u) ⊆ e '' D →
    IsPreconnected (complexToPolygonPlane '' (e '' D))ᶜ →
    ¬ Bornology.IsBounded (complexToPolygonPlane '' (e '' D))ᶜ →
    ∃ (M : CompactCutIsotopy Γ C) (G : ℝ×ℝ → ℂ), ContDiff ℝ ∞ G ∧
      (∀ s x, x ∉ Icc a b → G (s,x) = f x) ∧
      (∀ (t : unitInterval) (x : ℍ), OrbitSurface.projection Γ x ∉ OrbitSurface.projection Γ '' W → M.coverLift (t,x) = x) ∧
      (∀ x ∈ Icc A B, M.coverLift (1,q x) =
        P • ambientCuspUpper 0 (if flip then level else -level, (G (1,x)).re)) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z := by
  dsimp only
  intro hFlatL hFlatR hAbove hReA hReUV hReB hChord hExterior hUnbounded
  obtain ⟨M, G, hG, hOutside, hOff, hTerminal, hFixedThroughout⟩ :=
    exists_actual_cut_motion_to_terminal_level_in_smooth_chart_separated_sheet
      U W D hU hW hD hDW hWU hInj hInside (originalCuspSecantChart P flip)
      (originalCuspSecantChart_contDiff_inverse P flip)
      (originalCuspSecantChart_contDiffAt_upper P flip)
      q hq (originalCuspSecantChart_contDiff_curve P flip q hq)
      hAa hal hlc hcu huv hvd hdr hrb hbB hSimple hReg hOldU hOldW hOldD hRemote fixed hFixed
      level hFlatL hFlatR hAbove hReA hReUV hReB hChord hExterior hUnbounded
  refine ⟨M, G, hG, hOutside, hOff, ?_, hFixedThroughout⟩
  intro x hx
  rw [hTerminal x hx, originalCuspSecantChart_inverse_point]

/-- A separated terminal cap and its fixed complementary tail determine
the entire actual parabolic lift, with the original deck and regularity. -/
theorem actual_cusp_horocycle_endpoint_of_separated_period
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (M : CompactCutIsotopy Γ C) (P : SL(2, ℝ)) (flip : Bool)
    (γ : Γ) (shift : ℝ) (hShift : shift ≠ 0)
    (hform : WP.Geometry.HyperbolicMargulis.inFrame P γ.val =
        WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent shift ∨
      WP.Geometry.HyperbolicMargulis.inFrame P γ.val =
        -WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent shift)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun x => (q x : ℂ)) t ≠ 0)
    (hDeck : ∀ t, q (t + 1) = γ • q t) (A B level : ℝ)
    (θ : ℝ → ℝ)
    (hCap : ∀ t ∈ Icc A B,
      M.coverLift (1, q t) = P • ambientCuspUpper 0 (if flip then level else -level, θ t))
    (hTailFixed : ∀ t ∈ Icc B (A + 1), M.coverLift (1, q t) = q t)
    (hTailLevel : ∀ t ∈ Icc B (A + 1), (originalCuspSecantChart P flip (q t)).im = level) :
    let w (t : ℝ) := M.coverLift (1, q t)
    (∀ t, w (t + 1) = γ • w t) ∧
    ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧
    (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
    (∀ S : Set ℝ, InjOn (OrbitSurface.projection Γ ∘ q) S →
      InjOn (OrbitSurface.projection Γ ∘ w) S) ∧
    range w = range (fun s : ℝ => P • ambientCuspUpper 0 (if flip then level else -level, s)) := by
  let w (t : ℝ) := M.coverLift (1, q t)
  have hWDeck (t : ℝ) : w (t + 1) = γ • w t := by
    change M.coverLift (1, q (t + 1)) = _
    rw [hDeck, M.coverLift_smul]
  obtain ⟨hSmooth, hRegular, hInjective⟩ := M.regular_endpoint_coverLift q hq hReg
  refine ⟨hWDeck, hSmooth, hRegular, hInjective, ?_⟩
  apply originalCuspSecantChart_range_of_period_level P γ.val flip shift hShift hform w
    (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hSmooth.continuous) hWDeck A level
  intro t ht
  by_cases hB : t ≤ B
  · change (originalCuspSecantChart P flip (M.coverLift (1, q t))).im = level
    rw [hCap t ⟨ht.1, hB⟩, originalCuspSecantChart_point]
    cases flip <;> simp
  · have h : t ∈ Icc B (A + 1) := ⟨le_of_not_ge hB, ht.2.le⟩
    change (originalCuspSecantChart P flip (M.coverLift (1, q t))).im = level
    rw [hTailFixed t h]
    exact hTailLevel t h

end WP.Spectral.RelativeGeodesic
