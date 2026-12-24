import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicLocalMeridianGraphFlattening
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiEarMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothFermiGerm

/-! Compactly flatten an actual original Fermi germ near the chosen
meridian, with the same angular coordinate of each original lifted point. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Filter Function Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2,ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- The vertical segment between the old seam point and target level
produces a localized motion of the exact original cut and covering lift. -/
theorem exists_actual_cut_meridian_germ_motion
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2,ℝ)) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (s₀ r : ℝ)
    (hSegment : ∀ t∈Icc (0:ℝ) 1, frame • fermiPoint (f s₀+t*(r-f s₀)) s₀∈V)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t z, z∉OrbitSurface.projection Γ '' V → A.map t z=z) ∧
      (∀ᶠ s in 𝓝 s₀, A.coverLift (1,frame • fermiPoint (f s) s)=frame • fermiPoint r s) ∧
      ∀ (t : unitInterval) z, z∈fixed → A.coverLift (t,z)=z := by
  let e := originalFermiSecantChart frame
  let χ := Complex.equivRealProdCLM.symm
  let W : Set (ℝ×ℝ) := χ ⁻¹' (e '' V)
  have hW : IsOpen W := (e.isOpenMap _ hV).preimage χ.continuous
  have hSegment' (t : ℝ) (ht : t∈Icc 0 1) : (s₀,f s₀+t*(r-f s₀))∈W := by
    exact ⟨frame • fermiPoint (f s₀+t*(r-f s₀)) s₀,hSegment t ht,
      originalFermiSecantChart_point frame _ _⟩
  obtain ⟨a,b,g,hs₀,hg,hAgree,hGerm,hTrack⟩ :=
    exists_local_meridian_graph_flattening f hf s₀ r W hW hSegment'
  let G (p : ℝ×ℝ) := χ (p.2, f p.2+p.1*(g p.2-f p.2))
  have hG : ContDiff ℝ ∞ G := χ.contDiff.comp (contDiff_snd.prodMk
    ((hf.comp contDiff_snd).add (contDiff_fst.mul ((hg.sub hf).comp contDiff_snd))))
  have hRe (t x : ℝ) : (G (t,x)).re=x := rfl
  have hSimple (t : unitInterval) : InjOn (fun x => G (t.val,x)) (Icc a b) := by
    intro x _ y _ he
    simpa only [hRe] using congrArg Complex.re he
  have hRegular (t : unitInterval) (x : ℝ) (_ : x∈Icc a b) :
      deriv (fun y => G (t.val,y)) x≠0 := by
    intro h0
    have hSmooth := hG.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ (fun y : ℝ => (t.val,y)))
    have hDer := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hSmooth.differentiable (by simp) x).hasDerivAt)
    change HasDerivAt (fun y : ℝ => (G (t.val,y)).re)
      (Complex.reCLM (deriv (fun y : ℝ => G (t.val,y)) x)) x at hDer
    rw [h0,map_zero] at hDer
    rw [show (fun y : ℝ => (G (t.val,y)).re) = id from funext (hRe t.val)] at hDer
    exact one_ne_zero ((hasDerivAt_id x).unique hDer)
  have hGIn (t : unitInterval) (x : ℝ) (hx : x∈Icc a b) : G (t.val,x)∈e '' V :=
    hTrack ⟨(x,t.val),⟨hx,t.property⟩,rfl⟩
  have hSame (t : unitInterval) : EqOn (fun x => G (t.val,x)) (fun x => G (0,x)) (Icc a b)ᶜ := by
    intro x hx
    have hEq := hAgree (show x∉Ioo a b from fun h => hx (Ioo_subset_Icc_self h))
    simp [G,hEq]
  obtain ⟨M,hMOut,hM,hMFixed⟩ := exists_actual_cut_motion_of_smooth_fermi_plane_arc_family
    V hV hInj hInside frame G hG hSimple hRegular hGIn hSame fixed hFixed
  refine ⟨M,hMOut,?_,hMFixed⟩
  filter_upwards [isOpen_Ioo.mem_nhds hs₀,hGerm] with s hs hgerm
  have hStart : e.symm (G (0,s))=frame • fermiPoint (f s) s := by
    apply e.injective
    rw [e.apply_symm_apply,originalFermiSecantChart_point]
    simp [G,χ]
    rfl
  have hEnd : e.symm (G (1,s))=frame • fermiPoint r s := by
    apply e.injective
    rw [e.apply_symm_apply,originalFermiSecantChart_point]
    simp [G,χ,show g s=r from hgerm]
    rfl
  exact hStart ▸ ((hM s (Ioo_subset_Icc_self hs)).trans hEnd)

/-- The old transverse lifted arc gives a smooth local radial graph in
its own original physical angular coordinate. -/
theorem original_transverse_fermi_meridian_germ
    (frame : SL(2,ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (x₀ : ℝ) :
    let θ (x : ℝ) := (originalFermiSecantChart frame (q x)).re
    deriv θ x₀ ≠ 0 → ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ x in 𝓝 x₀, q x=frame • fermiPoint (f (θ x)) (θ x) := by
  let e := originalFermiSecantChart frame
  let θ (x : ℝ) := (e (q x)).re
  let ρ (x : ℝ) := (e (q x)).im
  have hEq := originalFermiSecantChart_contDiff_curve frame q hq
  have hθ : ContDiff ℝ ∞ θ := Complex.reCLM.contDiff.comp hEq
  have hρ : ContDiff ℝ ∞ ρ := Complex.imCLM.contDiff.comp hEq
  change deriv θ x₀ ≠ 0 → _
  intro hDer
  obtain ⟨inv,_,hLeft,hRight⟩ := exists_smooth_local_inverse_neighborhood
    (Eventually.of_forall fun x => hθ.contDiffAt (x := x)) hDer
  have hInv : ∀ᶠ s in 𝓝 (θ x₀), ContDiffAt ℝ ∞ (ρ ∘ inv) s := by
    filter_upwards [hRight] with s hs
    exact hρ.contDiffAt.comp s hs.2
  obtain ⟨f,hf,hfEq⟩ := exists_global_smooth_real_germ hInv
  refine ⟨f,hf,?_⟩
  filter_upwards [hLeft,hθ.continuous.continuousAt.eventually hfEq] with x hx he
  have hr : ρ x=f (θ x) := by simpa only [Function.comp_apply,hx] using he
  apply e.injective
  rw [originalFermiSecantChart_point]
  exact Complex.ext rfl hr

/-- Flatten the original lifted trace near the actual crossing. Each
old parameter has its own retained angular coordinate at the new level. -/
theorem exists_actual_cut_motion_flattening_original_meridian_lift
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2,ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ))) (x₀ r : ℝ)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let E := originalFermiSecantChart frame
    let θ (x : ℝ) := (E (q x)).re
    let ρ := (E (q x₀)).im
    deriv θ x₀ ≠ 0 →
    (∀ t ∈ Icc (0 : ℝ) 1, frame • fermiPoint (ρ+t*(r-ρ)) (θ x₀)∈V) →
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t z, z∉OrbitSurface.projection Γ '' V → A.map t z=z) ∧
      (∀ᶠ x in 𝓝 x₀, A.coverLift (1,q x)=frame • fermiPoint r (θ x)) ∧
      ∀ (t : unitInterval) z, z∈fixed → A.coverLift (t,z)=z := by
  let E := originalFermiSecantChart frame
  let θ (x : ℝ) := (E (q x)).re
  let ρ := (E (q x₀)).im
  change deriv θ x₀ ≠ 0 → _
  intro hθ hSeg
  obtain ⟨f,hf,hOld⟩ := original_transverse_fermi_meridian_germ frame q hq x₀ hθ
  have hAt : ρ=f (θ x₀) := by
    have h := congrArg (fun z : ℍ => (E z).im) hOld.self_of_nhds
    simpa only [E,originalFermiSecantChart_point] using h
  have hSeg' (t : ℝ) (ht : t∈Icc 0 1) : frame • fermiPoint (f (θ x₀)+t*(r-f (θ x₀))) (θ x₀)∈V := by
    rw [←hAt]
    exact hSeg t ht
  obtain ⟨A,hA,hMotion,hKeep⟩ := exists_actual_cut_meridian_germ_motion V hV hInj hInside
    frame f hf (θ x₀) r hSeg' fixed hFixed
  have hCont : Continuous θ := Complex.continuous_re.comp (E.continuous.comp
    (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous))
  refine ⟨A,hA,?_,hKeep⟩
  filter_upwards [hOld,hCont.continuousAt.eventually hMotion] with x hx he
  exact (congrArg (fun v => A.coverLift (1,v)) hx).trans he

end WP.Spectral.RelativeGeodesic
