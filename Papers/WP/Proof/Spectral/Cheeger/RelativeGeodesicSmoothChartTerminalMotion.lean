import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedPlanarReturn
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPeriodicPlacement

/-! Keep the wider original lifted arc while performing the exact level
placement in its separated compact inner support. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

/-- The physical relative motion tracks every point in the original wider
arc, keeps all projected points outside the inner chart fixed throughout,
and lands the whole tracked arc on the exact horizontal level of the given chart. -/
theorem exists_actual_cut_motion_to_terminal_level_in_smooth_chart_separated_sheet
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (U W D : Set ℍ) (hU : IsOpen U) (hW : IsOpen W) (hD : IsOpen D) (hDW : D ⊆ W) (hWU : W ⊆ U)
    (hInj : InjOn (OrbitSurface.projection Γ) U)
    (hInside : OrbitSurface.projection Γ '' U ⊆ interior (imageDomain Γ C))
    (e : ℍ ≃ₜ ℂ) (hInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (hFwd : ∀ z : ℍ, ContDiffAt ℝ ∞ (fun w : ℂ => e (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) (heq : ContDiff ℝ ∞ (e ∘ q))
    {A a l c u v d r b B : ℝ}
    (hAa : A<a) (hal : a<l) (hlc : l<c) (hcu : c<u) (huv : u<v) (hvd : v<d)
    (hdr : d<r) (hrb : r<b) (hbB : b<B)
    (hSimple : InjOn q (Icc A B)) (hReg : ∀ x ∈ Icc A B, deriv (fun y => (q y : ℂ)) x ≠ 0)
    (hOldU : q '' Icc A B ⊆ U) (hOldW : q '' Icc a b ⊆ W) (hOldD : q '' Icc c d ⊆ D)
    (hRemote : q '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W))
    (level : ℝ) :
    let f := e ∘ q
    (∀ x ∈ Icc A u, (f x).im = level) → (∀ x ∈ Icc v B, (f x).im = level) →
    (∀ x ∈ Ioo u v, level < (f x).im) → (f A).re < (f u).re → (f u).re < (f v).re → (f v).re < (f B).re →
    segment ℝ (f v) (f u) ⊆ e '' D →
    IsPreconnected (complexToPolygonPlane '' (e '' D))ᶜ →
    ¬ Bornology.IsBounded (complexToPolygonPlane '' (e '' D))ᶜ →
    ∃ (M : CompactCutIsotopy Γ C) (G : ℝ×ℝ → ℂ), ContDiff ℝ ∞ G ∧
      (∀ s x, x ∉ Icc a b → G (s,x) = f x) ∧
      (∀ (t : unitInterval) (x : ℍ), OrbitSurface.projection Γ x ∉ OrbitSurface.projection Γ '' W → M.coverLift (t,x) = x) ∧
      (∀ x ∈ Icc A B, M.coverLift (1,q x) = e.symm ⟨(G (1,x)).re, level⟩) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z := by
  let f := e ∘ q
  let J := Icc A B
  dsimp only
  intro hFlatL hFlatR hAbove hReA hReUV hReB hChord hExterior hUnbounded
  have hAbB : Icc a b ⊆ Icc A B := Icc_subset_Icc hAa.le hbB.le
  have hf : ContDiff ℝ ∞ f := heq
  let ψ (x : ℂ) := (e.symm x : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := hInv
  have hComp : ψ ∘ f = fun x => (q x : ℂ) := by
    funext x
    change ((e.symm (e (q x)) : ℍ) : ℂ) = _
    rw [e.symm_apply_apply]
  have hfReg (x : ℝ) (hx : x ∈ J) : deriv f x ≠ 0 := by
    intro he
    have hd := ((hψ.differentiable (by simp) (f x)).hasFDerivAt.comp_hasDerivAt x
      ((hf.differentiable (by simp) x).hasDerivAt)).deriv
    rw [hComp,he,map_zero] at hd
    exact hReg x hx hd
  have hfSimple : InjOn f J := fun _ hx _ hy h => hSimple hx hy (e.injective h)
  have hFInU : f '' Icc A B ⊆ e '' U := by change (e ∘ q) '' Icc A B ⊆ _; rw [image_comp]; exact image_mono hOldU
  have hFInW : f '' Icc a b ⊆ e '' W := by change (e ∘ q) '' Icc a b ⊆ _; rw [image_comp]; exact image_mono hOldW
  have hFInD : f '' Icc c d ⊆ e '' D := by change (e ∘ q) '' Icc c d ⊆ _; rw [image_comp]; exact image_mono hOldD
  have hFRemote : f '' (Icc A B \ Ioo l r) ⊆ (closure (e '' D))ᶜ := by
    rintro _ ⟨t,ht,rfl⟩ h
    rw [←e.image_closure] at h
    obtain ⟨x,hx,he⟩ := h
    exact hRemote (mem_image_of_mem q ht) (e.injective he ▸ hx)
  obtain ⟨ζ,hζ,hPrep⟩ := exists_actual_cut_motion_to_C1_close_chart_arc_with_inner_support
    U W hU hW hInj hInside e hInv q hq heq hAbB hSimple hReg hOldU hOldW fixed hFixed
  obtain ⟨G,hG,hOutside,hC1,hSafe,hLevel⟩ := exists_smooth_regular_terminal_level_from_separated_cap
    f hf hAa hal hlc hcu huv hvd hdr hrb hbB hζ hfSimple hfReg (e '' U) (e '' W) (e '' D)
    (e.isOpenMap _ hU) (e.isOpenMap _ hW) (e.isOpenMap _ hD) (image_mono hDW) (image_mono hWU)
    hFInU hFInW hFInD hFRemote level hFlatL hFlatR hAbove hReA hReUV hReB hChord ⟨hExterior,hUnbounded⟩
  let g (x : ℝ) := G (0,x)
  have hg : ContDiff ℝ ∞ g := hG.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨M,hMOff,hM,hKeepM⟩ := hPrep g hg (hOutside 0) (fun x hx => hC1 x (hAbB hx))
  obtain ⟨T,hTOff,hT,hKeepT⟩ := exists_actual_cut_motion_of_smooth_plane_arc_family_in_chart_with_inner_support
    U W hU hW hInj hInside e hInv hFwd hAbB G hG (fun s => (hSafe s).1) (fun s => (hSafe s).2.1)
      (fun s => (hSafe s).2.2.1) (fun s => (hSafe s).2.2.2)
      (fun s x hx => (hOutside s.val x hx).trans (hOutside 0 x hx).symm) fixed hFixed
  refine ⟨M.followedBy T,G,hG,hOutside,?_,?_,?_⟩
  · intro s x hx
    have hOff : ∀ t : unitInterval, (M.followedBy T).map t.val (OrbitSurface.projection Γ x) = OrbitSurface.projection Γ x := by
      intro t
      change T.map t.val (M.map t.val (OrbitSurface.projection Γ x)) = _
      rw [hMOff t _ hx,hTOff t _ hx]
    exact (M.followedBy T).coverLift_eq_self_of_projected_fixed x hOff s
  · intro x hx
    rw [M.coverLift_followedBy,hM x hx,hT x hx]
    exact congrArg e.symm (Complex.ext rfl (hLevel x hx))
  · intro t z hz
    rw [M.coverLift_followedBy,hKeepM t z hz,hKeepT t z hz]

end WP.Spectral.RelativeGeodesic
