import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicLocalMeridianGraphFlattening
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPeriodicPlacement

/-! Shape the original Fermi seam into a single exact flat interval with
strict upper margins, using compact support in the inner physical sheet. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- Flatten a regular graph onto its prescribed level exactly on a central
subinterval, with all motion supported in the inner physical sheet. -/
theorem exists_actual_flat_interval_motion_in_chart_with_inner_support
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W) (hWV : W ⊆ V)
    (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (e : ℍ ≃ₜ ℂ) (hInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (hFwd : ∀ z : ℍ, ContDiffAt ℝ ∞ (fun w : ℂ => e (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {A B s₀ : ℝ} (hs₀ : s₀ ∈ Ioo A B) (r : ℝ)
    (hAbove : ∀ x ∈ Icc A B, r < f x)
    (hGraph : ∀ x ∈ Icc A B, e.symm ⟨x, f x⟩ ∈ V)
    (hSegment : ∀ t ∈ Icc (0 : ℝ) 1, e.symm ⟨s₀, f s₀ + t * (r - f s₀)⟩ ∈ W)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    ∃ (c d : ℝ) (g : ℝ → ℝ) (M : CompactCutIsotopy Γ C),
      A < c ∧ c < s₀ ∧ s₀ < d ∧ d < B ∧ ContDiff ℝ ∞ g ∧
      (∀ x ∈ Icc c d, g x = r) ∧ (∀ x ∈ Icc A B, x ∉ Icc c d → r < g x) ∧
      (∀ (t : unitInterval) x, OrbitSurface.projection Γ x ∉ OrbitSurface.projection Γ '' W → M.coverLift (t,x) = x) ∧
      (∀ x ∈ Icc A B, M.coverLift (1,e.symm ⟨x, f x⟩) = e.symm ⟨x, g x⟩) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z := by
  let χ := Complex.equivRealProdCLM.symm
  let U : Set (ℝ×ℝ) := χ ⁻¹' (e '' W) ∩ (Ioo A B ×ˢ univ)
  have hU : IsOpen U := ((e.isOpenMap _ hW).preimage χ.continuous).inter (isOpen_Ioo.prod isOpen_univ)
  have hSeg' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (s₀,f s₀+t*(r-f s₀)) ∈ U :=
    ⟨⟨_,hSegment t ht,e.apply_symm_apply _⟩,hs₀,mem_univ _⟩
  obtain ⟨a,c,d,b,ψ,ha,hc,hd,hb,hψ,hψRange,hψSupport,hψOne,hTrack⟩ :=
    exists_local_meridian_graph_flattening_with_exact_flat_interval f hf s₀ r U hU hSeg'
  let g (x : ℝ) := f x+ψ x*(r-f x)
  have hg : ContDiff ℝ ∞ g := hf.add (hψ.mul (contDiff_const.sub hf))
  have hab : a < b := ha.trans (hc.trans (hd.trans hb))
  have hPoint (x t : ℝ) (hx : x ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) :
      (x,f x+t*(g x-f x)) ∈ U := hTrack ⟨(x,t),⟨hx,ht⟩,rfl⟩
  have hA : A < a := (hPoint a 0 ⟨le_rfl,hab.le⟩ ⟨le_rfl,zero_le_one⟩).2.1.1
  have hB : b < B := (hPoint b 0 ⟨hab.le,le_rfl⟩ ⟨le_rfl,zero_le_one⟩).2.1.2
  have hSub : Icc a b ⊆ Icc A B := Icc_subset_Icc hA.le hB.le
  have hEq (x : ℝ) (hx : x ∉ Ioo a b) : g x = f x := by
    have he : ψ x = 0 := notMem_support.mp (hψSupport.symm ▸ hx)
    simp [g,he]
  let G (p : ℝ×ℝ) := χ (p.2,f p.2+p.1*(g p.2-f p.2))
  have hG : ContDiff ℝ ∞ G := χ.contDiff.comp (contDiff_snd.prodMk
    ((hf.comp contDiff_snd).add (contDiff_fst.mul ((hg.sub hf).comp contDiff_snd))))
  have hRe (t x : ℝ) : (G (t,x)).re = x := rfl
  have hSimple (t : unitInterval) : InjOn (fun x => G (t.val,x)) (Icc A B) := by
    intro x _ y _ he
    simpa only [hRe] using congrArg Complex.re he
  have hReg (t : unitInterval) (x : ℝ) (_ : x ∈ Icc A B) : deriv (fun y => G (t.val,y)) x ≠ 0 := by
    intro h0
    have hSmooth := hG.comp (contDiff_const.prodMk contDiff_id :
      ContDiff ℝ ∞ (fun y : ℝ => (t.val,y)))
    have hDer := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hSmooth.differentiable (by simp) x).hasDerivAt)
    change HasDerivAt (fun y : ℝ => (G (t.val,y)).re)
      (Complex.reCLM (deriv (fun y : ℝ => G (t.val,y)) x)) x at hDer
    rw [h0,map_zero,show (fun y : ℝ => (G (t.val,y)).re) = id from funext (hRe t.val)] at hDer
    exact one_ne_zero ((hasDerivAt_id x).unique hDer)
  have hGInW (t : unitInterval) (x : ℝ) (hx : x ∈ Icc a b) : G (t.val,x) ∈ e '' W :=
    (hPoint x t.val hx t.property).1
  have hGIn (t : unitInterval) (x : ℝ) (hx : x ∈ Icc A B) : G (t.val,x) ∈ e '' V := by
    by_cases h : x ∈ Icc a b
    · exact image_mono hWV (hGInW t x h)
    have he : g x = f x := hEq x (fun h' => h (Ioo_subset_Icc_self h'))
    refine ⟨_,hGraph x hx,?_⟩
    rw [e.apply_symm_apply]
    simp [G, χ, he]
    rfl
  have hSame (t : unitInterval) : EqOn (fun x => G (t.val,x)) (fun x => G (0,x)) (Icc a b)ᶜ := by
    intro x hx
    simp [G,hEq x (fun h => hx (Ioo_subset_Icc_self h))]
  obtain ⟨M,hM,hAct,hKeep⟩ := exists_actual_cut_motion_of_smooth_plane_arc_family_in_chart_with_inner_support
    V W hV hW hInj hInside e hInv hFwd hSub G hG hSimple hReg hGIn hGInW hSame fixed hFixed
  refine ⟨c,d,g,M,hA.trans ha,hc,hd,hb.trans hB,hg,?_,?_,?_,?_,hKeep⟩
  · intro x hx
    simp [g,(hψOne x).mpr hx]
  · intro x hX hx
    have hψx := hψRange (mem_range_self x)
    have hOne : ψ x < 1 := lt_of_le_of_ne hψx.2 (fun h => hx ((hψOne x).mp h))
    have hPos := mul_pos (sub_pos.mpr hOne) (sub_pos.mpr (hAbove x hX))
    dsimp only [g]
    nlinarith only [hPos]
  · intro t x hx
    exact M.coverLift_eq_self_of_projected_fixed x (fun u => hM u _ hx) t
  · intro x hx
    have hStart : e.symm (G (0,x)) = e.symm ⟨x, f x⟩ := by
      apply e.injective
      rw [e.apply_symm_apply, e.apply_symm_apply]
      simp [G,χ]
      rfl
    have hEnd : e.symm (G (1,x)) = e.symm ⟨x, g x⟩ := by
      apply e.injective
      rw [e.apply_symm_apply, e.apply_symm_apply]
      simp [G,χ]
      rfl
    exact hStart ▸ ((hAct x hx).trans hEnd)

/-- The exact original angular graph is unchanged outside the active
interval, has its prescribed level exactly on the flat subinterval, and
stays strictly on the old outer side elsewhere in its wider graph. -/
theorem exists_actual_fermi_flat_interval_motion_with_inner_support
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
    (V W : Set ℍ) (hV : IsOpen V) (hW : IsOpen W) (hWV : W ⊆ V)
    (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) {A B s₀ : ℝ} (hs₀ : s₀ ∈ Ioo A B) (r : ℝ)
    (hAbove : ∀ x ∈ Icc A B, r < f x)
    (hGraph : ∀ x ∈ Icc A B, frame • fermiPoint (f x) x ∈ V)
    (hSegment : ∀ t ∈ Icc (0 : ℝ) 1, frame • fermiPoint (f s₀+t*(r-f s₀)) s₀ ∈ W)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' W)) :
    ∃ (c d : ℝ) (g : ℝ → ℝ) (M : CompactCutIsotopy Γ C),
      A < c ∧ c < s₀ ∧ s₀ < d ∧ d < B ∧ ContDiff ℝ ∞ g ∧
      (∀ x ∈ Icc c d, g x = r) ∧ (∀ x ∈ Icc A B, x ∉ Icc c d → r < g x) ∧
      (∀ (t : unitInterval) x, OrbitSurface.projection Γ x ∉ OrbitSurface.projection Γ '' W → M.coverLift (t,x) = x) ∧
      (∀ x ∈ Icc A B, M.coverLift (1,frame • fermiPoint (f x) x) = frame • fermiPoint (g x) x) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → M.coverLift (t,z) = z := by
  let e := originalFermiSecantChart frame
  have hPoint (x y : ℝ) : e.symm ⟨x, y⟩ = frame • fermiPoint y x := by
    apply e.injective
    rw [e.apply_symm_apply, originalFermiSecantChart_point]
  simpa only [hPoint] using
    exists_actual_flat_interval_motion_in_chart_with_inner_support
      V W hV hW hWV hInj hInside e (originalFermiSecantChart_contDiff_inverse frame)
      (originalFermiSecantChart_contDiffAt_upper frame) f hf hs₀ r hAbove
      (fun x hx => hPoint x (f x) ▸ hGraph x hx)
      (fun t ht => hPoint s₀ (f s₀ + t * (r - f s₀)) ▸ hSegment t ht) fixed hFixed

end WP.Spectral.RelativeGeodesic
