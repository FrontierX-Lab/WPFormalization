import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothChartTerminalMotion

/-! Keep the wider original lifted arc while performing the exact level
placement in its separated compact inner support. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- The physical relative motion tracks every point in the original wider
arc, keeps all projected points outside the inner chart fixed throughout,
and lands the whole tracked arc on the exact Fermi parallel. -/
theorem exists_actual_cut_motion_to_fermi_terminal_level_in_separated_sheet
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (U W D : Set ℍ) (hU : IsOpen U) (hW : IsOpen W) (hD : IsOpen D) (hDW : D ⊆ W) (hWU : W ⊆ U)
    (hInj : InjOn (OrbitSurface.projection Γ) U)
    (hInside : OrbitSurface.projection Γ '' U ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    {A a l c u v d r b B : ℝ}
    (hAa : A<a) (hal : a<l) (hlc : l<c) (hcu : c<u) (huv : u<v) (hvd : v<d)
    (hdr : d<r) (hrb : r<b) (hbB : b<B)
    (hSimple : InjOn q (Icc A B)) (hReg : ∀ x ∈ Icc A B, deriv (fun y => (q y : ℂ)) x ≠ 0)
    (hOldU : q '' Icc A B ⊆ U) (hOldW : q '' Icc a b ⊆ W) (hOldD : q '' Icc c d ⊆ D)
    (hRemote : q '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W))
    (level : ℝ) :
    let e := originalFermiSecantChart frame
    let f := e ∘ q
    (∀ x ∈ Icc A u, (f x).im = level) → (∀ x ∈ Icc v B, (f x).im = level) →
    (∀ x ∈ Ioo u v, level < (f x).im) → (f A).re < (f u).re → (f u).re < (f v).re → (f v).re < (f B).re →
    segment ℝ (f v) (f u) ⊆ e '' D →
    IsPreconnected (complexToPolygonPlane '' (e '' D))ᶜ →
    ¬ Bornology.IsBounded (complexToPolygonPlane '' (e '' D))ᶜ →
    ∃ (M : CompactCutIsotopy Γ C) (G : ℝ×ℝ → ℂ), ContDiff ℝ ∞ G ∧
      (∀ s x, x ∉ Icc a b → G (s,x) = f x) ∧
      (∀ (t : unitInterval) (x : ℍ), OrbitSurface.projection Γ x ∉ OrbitSurface.projection Γ '' W → M.coverLift (t,x) = x) ∧
      (∀ x ∈ Icc A B, M.coverLift (1,q x) = frame • fermiPoint level (G (1,x)).re) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z := by
  dsimp only
  intro hFlatL hFlatR hAbove hReA hReUV hReB hChord hExterior hUnbounded
  let e := originalFermiSecantChart frame
  obtain ⟨M, G, hG, hOutside, hOff, hTerminal, hFixedThroughout⟩ :=
    exists_actual_cut_motion_to_terminal_level_in_smooth_chart_separated_sheet
      U W D hU hW hD hDW hWU hInj hInside e
      (originalFermiSecantChart_contDiff_inverse frame)
      (originalFermiSecantChart_contDiffAt_upper frame)
      q hq (originalFermiSecantChart_contDiff_curve frame q hq)
      hAa hal hlc hcu huv hvd hdr hrb hbB hSimple hReg hOldU hOldW hOldD hRemote fixed hFixed
      level hFlatL hFlatR hAbove hReA hReUV hReB hChord hExterior hUnbounded
  refine ⟨M, G, hG, hOutside, hOff, ?_, hFixedThroughout⟩
  intro x hx
  rw [hTerminal x hx]
  apply e.injective
  rw [e.apply_symm_apply, originalFermiSecantChart_point]

end WP.Spectral.RelativeGeodesic
