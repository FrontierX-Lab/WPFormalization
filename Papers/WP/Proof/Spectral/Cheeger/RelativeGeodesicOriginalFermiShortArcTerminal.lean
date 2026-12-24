import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularFermiReturnMotion

/-! The original smooth regular lifted arc with flat end germs is moved
exactly onto its physical target level along its original parameter. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- A regular original Fermi arc strictly above its target line between
flat exterior tails can be moved completely onto that line. The actual
covering endpoint retains the original arc parameter and the endpoint
germs, and each prescribed lift is fixed for the whole cut motion. -/
theorem exists_actual_cut_motion_of_regular_fermi_arc_to_exact_parallel
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) {a u v b : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b)
    (hSimple : InjOn q (Icc a b))
    (hReg : ∀ x ∈ Icc a b, deriv (fun y => (q y : ℂ)) x ≠ 0)
    (hQ : q '' Icc a b ⊆ V)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V))
    (r : ℝ) :
    let e := originalFermiSecantChart frame
    let f := e ∘ q
    let U := e '' V
    (∀ x ∈ Icc a u, (f x).im = r) → (∀ x ∈ Icc v b, (f x).im = r) →
    (∀ x ∈ Ioo u v, r < (f x).im) →
    (f a).re < (f u).re → (f u).re < (f v).re → (f v).re < (f b).re →
    segment ℝ (f v) (f u) ⊆ U →
    IsPreconnected (complexToPolygonPlane '' U)ᶜ →
    ¬ Bornology.IsBounded (complexToPolygonPlane '' U)ᶜ →
    ∃ (A : CompactCutIsotopy Γ C) (G : ℝ×ℝ → ℂ), ContDiff ℝ ∞ G ∧
      (∀ s x, x ∉ Ioo a b → G (s,x) = f x) ∧
      (∀ s : unitInterval, InjOn (fun x => G (s.val,x)) (Icc a b) ∧
        MapsTo (fun x => G (s.val,x)) (Icc a b) U ∧
        ∀ x ∈ Icc a b, deriv (fun y => G (s.val,y)) x ≠ 0) ∧
      (∀ x ∈ Icc a b, (G (1,x)).im = r) ∧
      (∀ t x, x ∉ OrbitSurface.projection Γ '' V → A.map t x = x) ∧
      (∀ x ∈ Icc a b, A.coverLift (1,q x) = frame • fermiPoint r (G (1,x)).re) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t,z) = z := by
  let e := originalFermiSecantChart frame
  let f := e ∘ q
  let U := e '' V
  let J := Icc a b
  dsimp only
  intro hLeft hRight hAbove hReA hReUV hReB hChord hExterior hUnbounded
  have hab : a < b := hau.trans (huv.trans hvb)
  have hf : ContDiff ℝ ∞ f := originalFermiSecantChart_contDiff_curve frame q hq
  let φ (z : ℂ) := (e.symm z : ℂ)
  have hφ : ContDiff ℝ ∞ φ := originalFermiSecantChart_contDiff_inverse frame
  have hComp : φ ∘ f = fun x => (q x : ℂ) := by
    funext x
    change ((e.symm (e (q x)) : ℍ) : ℂ) = _
    rw [e.symm_apply_apply]
  have hfReg (x : ℝ) (hx : x ∈ J) : deriv f x ≠ 0 := by
    intro h
    have hd := ((hφ.differentiable (by simp) (f x)).hasFDerivAt.comp_hasDerivAt x
      ((hf.differentiable (by simp) x).hasDerivAt)).deriv
    rw [hComp,h,map_zero] at hd
    exact hReg x hx hd
  have hfSimple : InjOn f J := fun _ hx _ hy h => hSimple hx hy (e.injective h)
  have hU : IsOpen U := e.isOpenMap _ hV
  have hFIn : f '' J ⊆ U := by
    change (e ∘ q) '' J ⊆ e '' V
    rw [image_comp]
    exact image_mono hQ
  let L := Complex.imCLM
  have hAext (x : ℝ) (hx : x ∈ Icc a ((a+u)/2)) : L (f x) ∈ ({r} : Set ℝ) :=
    mem_singleton_iff.mpr (hLeft x ⟨hx.1,by linarith [hx.2]⟩)
  have hBext (x : ℝ) (hx : x ∈ Icc ((b+v)/2) b) : L (f x) ∈ ({r} : Set ℝ) :=
    mem_singleton_iff.mpr (hRight x ⟨by linarith [hx.1],hx.2⟩)
  obtain ⟨ζ,hζ,hMotionA⟩ :=
    exists_actual_cut_motion_to_C1_close_fermi_chart_arc V hV hInj hInside frame q hq
      hSimple hReg hQ fixed hFixed
  obtain ⟨η,hη,hGlue⟩ :=
    exists_relative_smooth_rail_gluing_preserving_convex_values f hf hab hζ (hfReg a ⟨le_rfl,hab.le⟩)
      (hfReg b ⟨hab.le,le_rfl⟩) U hU L {r} (convex_singleton r) (by linarith) (by linarith) hAext hBext
  obtain ⟨a',b',F,ha',hb',hF,hInitA,hInitB,hNear,hLevel,hSafe,hConstA,hConstB⟩ :=
    exists_smooth_terminal_level_track_of_regular_return f (hf.of_le (by simp)) hau huv hvb hη
      hfSimple hfReg r hLeft hRight hAbove hReA hReUV hReB U hU hFIn hChord ⟨hExterior,hUnbounded⟩
  obtain ⟨G,hG,hOut,hGC,hGood,hFar⟩ :=
    hGlue a' b' ha' hb' F hF hInitA hInitB hNear hSafe
      (fun x hx => mem_singleton_iff.mpr (hLevel x hx)) hConstA hConstB
  let g (x : ℝ) := G (0,x)
  have hg : ContDiff ℝ ∞ g := hG.comp (contDiff_const.prodMk contDiff_id)
  have hOutside (s : ℝ) (x : ℝ) (hx : x ∉ Icc a b) : G (s,x) = f x :=
    hOut s x (fun h => hx (Ioo_subset_Icc_self h))
  obtain ⟨A,hAFix,hA,hKeepA⟩ := hMotionA g hg (fun x hx => hOutside 0 x hx) hGC
  obtain ⟨B,hBFix,hB,hKeepB⟩ :=
    exists_actual_cut_motion_of_smooth_fermi_plane_arc_family V hV hInj hInside frame G hG
      (fun s => (hGood s).1) (fun s => (hGood s).2.2) (fun s => (hGood s).2.1)
      (fun s x hx => (hOutside s.val x hx).trans (hOutside 0 x hx).symm) fixed hFixed
  have hExact (x : ℝ) (hx : x ∈ J) : (G (1,x)).im = r := mem_singleton_iff.mp (hFar x hx)
  refine ⟨A.followedBy B,G,hG,hOut,hGood,hExact,?_,?_,?_⟩
  · intro s x hx
    change B.map s (A.map s x) = x
    rw [hAFix s x hx,hBFix s x hx]
  · intro x hx
    rw [A.coverLift_followedBy,hA x hx,hB x hx]
    apply e.injective
    rw [e.apply_symm_apply,originalFermiSecantChart_point]
    exact Complex.ext rfl (hExact x hx)
  · intro t z hz
    rw [A.coverLift_followedBy,hKeepA t z hz,hKeepB t z hz]

end WP.Spectral.RelativeGeodesic
