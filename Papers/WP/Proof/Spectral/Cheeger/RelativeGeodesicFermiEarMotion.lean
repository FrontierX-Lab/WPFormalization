import Math.Analysis.SmoothPolygonArcFamily
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc
import Papers.WP.Proof.Topology.PlanarPolygonTimedEar

/-! Compact cut motions of timed ears in the original Fermi frame and their exact lifts. -/

section

/-! The original physical Fermi chart turns a smooth regular family of
plane arcs into a supported motion of the same original cut. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Function Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.FilledWeightCocycle

namespace WP.Spectral.RelativeGeodesic

private theorem originalFermiSecantChart_contDiffAt_upper
    (frame : SL(2, ℝ)) (z : ℍ) :
    ContDiffAt ℝ ∞ (fun w : ℂ => originalFermiSecantChart frame (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  let U (w : ℂ) := UpperHalfPlane.ofComplex w
  have hId : (fun w : ℂ => (U w : ℂ)) =ᶠ[𝓝 (z : ℂ)] id := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [show U w = (⟨w, hw⟩ : ℍ) from UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    rfl
  have hU : ContDiffAt ℝ ∞ (fun w : ℂ => (U w : ℂ)) (z : ℂ) :=
    contDiffAt_id.congr_of_eventuallyEq hId
  let Q (w : ℂ) := frame⁻¹ • U w
  have ha : AnalyticAt ℂ (mobiusComplex frame⁻¹) (U (z : ℂ) : ℂ) :=
    UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ frame⁻¹) (by simp) (U z)
  have hA : ContDiffAt ℂ ∞ (mobiusComplex frame⁻¹) (U (z : ℂ) : ℂ) := ha.contDiffAt
  have hQ : ContDiffAt ℝ ∞ (fun w : ℂ => (Q w : ℂ)) (z : ℂ) := by
    simpa only [Function.comp_def, Q, mobiusComplex, UpperHalfPlane.ofComplex_apply] using
      (hA.restrict_scalars ℝ).comp (z : ℂ) hU
  have hRe := Complex.reCLM.contDiff.contDiffAt.comp (z : ℂ) hQ
  have hIm := Complex.imCLM.contDiff.contDiffAt.comp (z : ℂ) hQ
  let r (t : ℂ) := (fermiCoordinates (Q t)).1
  let s (t : ℂ) := (fermiCoordinates (Q t)).2
  have hr : ContDiffAt ℝ ∞ r (z : ℂ) :=
    Real.contDiff_arsinh.contDiffAt.comp (z : ℂ) (hRe.div hIm (Q z).im_ne_zero)
  have hs : ContDiffAt ℝ ∞ s (z : ℂ) :=
    (hIm.log (Q z).im_ne_zero).add
      ((Real.contDiff_cosh.contDiffAt.comp (z : ℂ) hr).log (Real.cosh_pos (r z)).ne')
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp (z : ℂ) (hs.prodMk hr)

private theorem originalFermiSecantChart_preserves_nonzero_velocity
    (frame : SL(2, ℝ)) (p : ℝ → ℂ) {t : ℝ}
    (hp : ContDiffAt ℝ ∞ p t) (h : deriv p t ≠ 0) :
    deriv (fun x => ((originalFermiSecantChart frame).symm (p x) : ℂ)) t ≠ 0 := by
  let e := originalFermiSecantChart frame
  let q (x : ℝ) := ((e.symm (p x) : ℍ) : ℂ)
  have hq : ContDiffAt ℝ ∞ q t :=
    (originalFermiSecantChart_contDiff_inverse frame).contDiffAt.comp t hp
  let G (z : ℂ) := e (UpperHalfPlane.ofComplex z)
  have hG : ContDiffAt ℝ ∞ G (q t) :=
    originalFermiSecantChart_contDiffAt_upper frame (e.symm (p t))
  have hEq : G ∘ q = p := by
    funext x
    change e (UpperHalfPlane.ofComplex (q x)) = p x
    rw [show UpperHalfPlane.ofComplex (q x) = e.symm (p x) from UpperHalfPlane.ofComplex_apply _]
    exact e.apply_symm_apply _
  intro hz
  have hDeriv := ((hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hq.differentiableAt (by simp)).hasDerivAt).deriv
  rw [hEq, hz, map_zero] at hDeriv
  exact h hDeriv

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- The original upper-half-plane lift of a jointly smooth physical
Fermi-plane family is realized at its endpoint by a compactly supported
motion in the original cut. -/
theorem exists_actual_cut_motion_of_smooth_fermi_plane_arc_family
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) {a b : ℝ}
    (F : ℝ × ℝ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hSimple : ∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc a b))
    (hReg : ∀ s : unitInterval, ∀ x ∈ Icc a b, deriv (fun y => F (s.val, y)) x ≠ 0)
    (hQ : ∀ s : unitInterval, ∀ x ∈ Icc a b, F (s.val, x) ∈ originalFermiSecantChart frame '' V)
    (hSame : ∀ s : unitInterval, EqOn (fun x => F (s.val, x)) (fun x => F (0, x)) (Icc a b)ᶜ)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let e := originalFermiSecantChart frame
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' V → A.map t x = x) ∧
      (∀ x ∈ Icc a b, A.coverLift (1, e.symm (F (0, x))) = e.symm (F (1, x))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  let e := originalFermiSecantChart frame
  let q (s : unitInterval) (x : ℝ) := e.symm (F (s.val, x))
  let G (p : ℝ × ℝ) : ℂ := (e.symm (F p) : ℂ)
  have hG : ContDiff ℝ ∞ G := (originalFermiSecantChart_contDiff_inverse frame).comp hF
  have hSmooth (s : unitInterval) : ContDiff ℝ ∞ (fun x => (q s x : ℂ)) :=
    hG.comp (contDiff_const.prodMk contDiff_id)
  have hFibre (s : ℝ) (x : ℝ) :
      deriv (fun y => G (s, y)) x = fderiv ℝ G (s, x) (0, 1) := by
    have hPair : HasDerivAt (fun y : ℝ => (s,y)) (0,1) x := by
      exact (hasDerivAt_const x s).prodMk (hasDerivAt_id x)
    have hg := ((hG.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt x hPair).deriv
    exact hg
  have hEval : Continuous (fun p : ℝ × ℝ => fderiv ℝ G p (0,1)) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hin (s : unitInterval) : q s '' Icc a b ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y, hy, he⟩ := hQ s x hx
    change e.symm (F (s.val, x)) ∈ V
    rwa [← he, e.symm_apply_apply]
  have hDerivCont : Continuous (fun p : unitInterval × Icc a b => deriv (fun x => (q p.1 x : ℂ)) p.2) := by
    have hEq : (fun p : unitInterval × Icc a b => deriv (fun x => (q p.1 x : ℂ)) p.2) =
        fun p => fderiv ℝ G (p.1.val, p.2.val) (0,1) :=
      funext fun p => hFibre p.1.val p.2.val
    rw [hEq]
    exact hEval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hValueCont : Continuous (fun p : unitInterval × Icc a b => (q p.1 p.2 : ℂ)) :=
    hG.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact exists_actual_cut_motion_of_regular_arc_family V hV hInj hInside q hSmooth
    (fun s x hx y hy he => hSimple s hx hy (e.symm.injective he))
    (fun s x hx => originalFermiSecantChart_preserves_nonzero_velocity frame (fun y => F (s.val, y))
      ((hF.comp (contDiff_const.prodMk contDiff_id)).contDiffAt (x := x)) (hReg s x hx))
    hin (fun s x hx => congrArg e.symm (hSame s hx)) hValueCont hDerivCont fixed hFixed


end WP.Spectral.RelativeGeodesic

end

section

/-! A smooth finite-vertex motion of simple polygons in one actual Fermi
projection sheet yields a supported motion of the rounded original arcs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Function Metric Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- A compact family of embedded polygonal arcs in the physical Fermi
plane can be rounded in one choice of scale and joined by actual cut
motion. It fixes the prescribed projected set and retains the exact
original parameter at the lifted endpoints. -/
theorem exists_actual_cut_motion_of_embedded_fermi_polygon_family_with_terminal_level
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℝ → ℂ) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (p : unitInterval → ℝ → ℂ)
    (hp : ∀ s : unitInterval, InjOn (p s) (Icc (t 0) (t (n + 1))))
    (hpCont : Continuous (fun q : unitInterval × Icc (t 0) (t (n + 1)) => p q.1 q.2))
    (hTrack : ∀ (s : unitInterval) x, x ∈ Icc (t 0) (t (n + 1)) →
      p s x ∈ originalFermiSecantChart frame '' V)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i)
    (hTail : ∀ i ∈ ({0, 1, n, n + 1} : Set ℕ), ∀ s : ℝ, w i s = w i 0)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let e := originalFermiSecantChart frame
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let B (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    (∀ i ≤ n, ∀ s : unitInterval, EqOn (p s) (B i s.val) (Icc (t i) (t (i + 1)))) →
    ∃ (A : CompactCutIsotopy Γ C) (F : ℝ × ℝ → ℂ), ContDiff ℝ ∞ F ∧
      (∀ (s : unitInterval) x, x ∈ Icc (t 0) (t (n + 1)) →
        ‖F (s.val, x) - p s x‖ ≤ η) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc (t 0) (t (n + 1)))) ∧
      (∀ u x, x ∉ OrbitSurface.projection Γ '' V → A.map u x = x) ∧
      (∀ x ∈ Icc (t 0) (t (n + 1)), A.coverLift (1, e.symm (F (0, x))) = e.symm (F (1, x))) ∧
      (∀ (u : unitInterval) z, z ∈ fixed → A.coverLift (u, z) = z) ∧
      ∀ r : ℝ, (∀ i ≤ n+1, (w i 1).im = r) → ∀ x ∈ Icc (t 0) (t (n+1)), (F (1,x)).im = r := by
  let e := originalFermiSecantChart frame
  let J := Icc (t 0) (t (n + 1))
  let S := range (fun q : unitInterval × J => p q.1 q.2)
  dsimp only
  intro hP
  have hS : IsCompact S := isCompact_range hpCont
  have hSV : S ⊆ e '' V := by
    rintro _ ⟨⟨s, x⟩, rfl⟩
    exact hTrack s x.val x.prop
  obtain ⟨ε, hε, hTube⟩ := hS.exists_thickening_subset_open (e.isOpenMap _ hV) hSV
  let δ := min η (ε / 2)
  have hδ : 0 < δ := lt_min hη (half_pos hε)
  have hδε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  obtain ⟨r, hr, F, hrD, hF, hClose, hSimple, hReg, hLeft, hRight, _, hLevel⟩ :=
    exists_smooth_regular_rounding_of_embedded_polygon_arc_family_preserving_linear_levels
      t ht n hn w hw p hp hpCont hd hδ hGap hP
  have hFInside (s : unitInterval) (x : ℝ) (hx : x ∈ J) : F (s.val, x) ∈ e '' V := by
    apply hTube (ball_subset_thickening (mem_range_self (f := fun q : unitInterval × J => p q.1 q.2)
      (s, ⟨x, hx⟩)) ε ?_)
    rw [mem_ball, dist_eq_norm]
    exact (hClose s x hx).trans_lt hδε
  have hSame (s : unitInterval) : EqOn (fun x => F (s.val, x)) (fun x => F (0, x)) Jᶜ := by
    intro x hx
    change F (s.val, x) = F (0, x)
    have h : x < t 0 ∨ t (n + 1) < x := by simpa only [J, mem_compl_iff, mem_Icc, not_and_or, not_le]
      using hx
    rcases h with h | h
    · have hx' : x ≤ t 1 - r := by linarith [hGap 0 (Nat.zero_le _)]
      rw [hLeft s.val x hx', hLeft 0 x hx']
      dsimp only [Nat.zero_add]
      rw [hTail 0 (by simp) s.val, hTail 1 (by simp) s.val]
    · have hx' : t n + r ≤ x := by linarith [hGap n le_rfl]
      rw [hRight s.val x hx', hRight 0 x hx']
      dsimp only
      rw [hTail n (by simp) s.val, hTail (n + 1) (by simp) s.val]
  obtain ⟨A, hA, hMove, hKeep⟩ := exists_actual_cut_motion_of_smooth_fermi_plane_arc_family
    V hV hInj hInside frame F hF hSimple hReg hFInside hSame fixed hFixed
  exact ⟨A, F, hF, fun s x hx => (hClose s x hx).trans (min_le_left _ _), hSimple, hA, hMove, hKeep,
    fun r hv => hLevel 1 Complex.imCLM.toLinearMap r hv⟩


/-- Realize the embedded rounded motion in the original cut chart. -/
theorem exists_actual_cut_motion_of_embedded_fermi_polygon_family
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℝ → ℂ) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (p : unitInterval → ℝ → ℂ)
    (hp : ∀ s : unitInterval, InjOn (p s) (Icc (t 0) (t (n + 1))))
    (hpCont : Continuous (fun q : unitInterval × Icc (t 0) (t (n + 1)) => p q.1 q.2))
    (hTrack : ∀ (s : unitInterval) x, x ∈ Icc (t 0) (t (n + 1)) →
      p s x ∈ originalFermiSecantChart frame '' V)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i)
    (hTail : ∀ i ∈ ({0, 1, n, n + 1} : Set ℕ), ∀ s : ℝ, w i s = w i 0)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let e := originalFermiSecantChart frame
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let B (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    (∀ i ≤ n, ∀ s : unitInterval, EqOn (p s) (B i s.val) (Icc (t i) (t (i + 1)))) →
    ∃ (A : CompactCutIsotopy Γ C) (F : ℝ × ℝ → ℂ), ContDiff ℝ ∞ F ∧
      (∀ (s : unitInterval) x, x ∈ Icc (t 0) (t (n + 1)) →
        ‖F (s.val, x) - p s x‖ ≤ η) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc (t 0) (t (n + 1)))) ∧
      (∀ u x, x ∉ OrbitSurface.projection Γ '' V → A.map u x = x) ∧
      (∀ x ∈ Icc (t 0) (t (n + 1)), A.coverLift (1, e.symm (F (0, x))) = e.symm (F (1, x))) ∧
      ∀ (u : unitInterval) z, z ∈ fixed → A.coverLift (u, z) = z := by
  dsimp only
  intro hP
  obtain ⟨A,F,hF,hClose,hSimple,hFix,hMove,hKeep,_⟩ := exists_actual_cut_motion_of_embedded_fermi_polygon_family_with_terminal_level
    V hV hInj hInside frame t ht n hn w hw p hp hpCont hTrack hd hη hGap hTail fixed hFixed hP
  exact ⟨A,F,hF,hClose,hSimple,hFix,hMove,hKeep⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! Exact finite schedules of safe original Fermi-plane vertex moves
give supported motion of their regular rounded lifts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- Every certified stage moves the literal vertices by affine
interpolation. The resulting physical cut motion follows a single
smooth rounding of this finite schedule in one original sheet. -/
theorem exists_actual_cut_motion_of_finite_fermi_vertex_schedule_with_terminal_level
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (W : ℕ → ℕ → ℂ) (m : ℕ) (hm : 0 < m)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i)
    (hTail : ∀ j ∈ ({0, 1, n, n+1} : Set ℕ), ∀ i ≤ m, W i j = W 0 j)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let e := originalFermiSecantChart frame
    let J := Icc (t 0) (t (n + 1))
    let a (w : ℕ → ℂ) (j : ℕ) (x : ℝ) :=
      w j + (x - t j) • ((t (j + 1) - t j)⁻¹ • (w (j + 1) - w j))
    (∀ i < m, ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ p : ℝ → ℂ, InjOn p J ∧ MapsTo p J (e '' V) ∧
        ∀ j ≤ n, EqOn p (a (fun k => W i k + s • (W (i + 1) k - W i k)) j)
          (Icc (t j) (t (j + 1)))) →
    ∃ (A : CompactCutIsotopy Γ C) (F : ℝ × ℝ → ℂ), ContDiff ℝ ∞ F ∧
      (∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j + 1)),
        ‖F (0, x) - a (W 0) j x‖ ≤ η ∧ ‖F (1, x) - a (W m) j x‖ ≤ η) ∧
      (∀ (s : unitInterval), InjOn (fun x => F (s.val, x)) J) ∧
      (∀ u x, x ∉ OrbitSurface.projection Γ '' V → A.map u x = x) ∧
      (∀ x ∈ J, A.coverLift (1, e.symm (F (0, x))) = e.symm (F (1, x))) ∧
      (∀ (u : unitInterval) z, z ∈ fixed → A.coverLift (u, z) = z) ∧
      ∀ r : ℝ, (∀ i ≤ n+1, (W m i).im = r) → ∀ x ∈ J, (F (1,x)).im = r := by
  let e := originalFermiSecantChart frame
  let J := Icc (t 0) (t (n + 1))
  let a (w : ℕ → ℂ) (j : ℕ) (x : ℝ) :=
    w j + (x - t j) • ((t (j + 1) - t j)⁻¹ • (w (j + 1) - w j))
  dsimp only
  intro hStage
  obtain ⟨v, hv, hZero, hFinal, hStep, hConstant⟩ := exists_smooth_finite_vertex_schedule W m
  let w (i : ℕ) (s : ℝ) := v i ((m : ℝ) * s)
  have hw (i : ℕ) : ContDiff ℝ ∞ (w i) := (hv i).comp (contDiff_const.mul contDiff_id)
  obtain ⟨P, hP, _, _, hPoly⟩ := exists_continuous_parametric_polyline t ht w (fun i => (hw i).continuous) n
  let Q (s : unitInterval) (x : ℝ) := P (s.val, x)
  have hQCont : Continuous (fun q : unitInterval × J => Q q.1 q.2) :=
    hP.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hQSafe (s : unitInterval) : InjOn (Q s) J ∧ MapsTo (Q s) J (e '' V) := by
    let r := (m : ℝ) * s.val
    have hr : r ∈ Icc (0 : ℝ) m := by
      refine ⟨mul_nonneg (Nat.cast_nonneg _) s.prop.1, ?_⟩
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) s.prop.2
    have hr' : r ∈ Icc (↑(0 : ℕ) : ℝ) m := by simpa only [Nat.cast_zero] using hr
    obtain ⟨i, hi, hs⟩ := exists_cell_of_finite_parameter_partition (fun i : ℕ => (i : ℝ)) m hm r hr'
    have hs' : r ∈ Icc (i : ℝ) ((i : ℝ) + 1) := by simpa only [Nat.cast_succ] using hs
    let τ := Real.smoothTransition (r - i)
    obtain ⟨p, hp, hpInside, hpCell⟩ := hStage i hi τ
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hVertex (j : ℕ) : w j s.val = W i j + τ • (W (i + 1) j - W i j) :=
      hStep i hi j r hs'
    have hEq : EqOn (Q s) p J := by
      intro x hx
      obtain ⟨j, hj, hx'⟩ := exists_cell_of_finite_parameter_partition t (n + 1) (by omega) x hx
      change P (s.val, x) = p x
      have hN : j ≤ n := by omega
      rw [hPoly j hN s.val x hx', hpCell j hN hx']
      dsimp only
      rw [hVertex j, hVertex (j + 1)]
    exact ⟨hp.congr hEq.symm, hpInside.congr hEq.symm⟩
  have hTail' (j : ℕ) (hj : j ∈ ({0, 1, n, n + 1} : Set ℕ)) (s : ℝ) : w j s = w j 0 := by
    have h := hConstant j (hTail j hj)
    dsimp only [w]
    rw [h, h]
  obtain ⟨A, F, hF, hClose, hSimple, hFix, hMove, hKeep, hLevel⟩ :=
    exists_actual_cut_motion_of_embedded_fermi_polygon_family_with_terminal_level
      V hV hInj hInside frame t ht n hn w hw Q
      (fun s => (hQSafe s).1) hQCont (fun s x hx => (hQSafe s).2 hx)
      hd hη hGap hTail' fixed hFixed (fun j hj s x hx => hPoly j hj s.val x hx)
  have hW0 (j : ℕ) : w j 0 = W 0 j := hZero j _ (by simp)
  have hWm (j : ℕ) : w j 1 = W m j := hFinal j _ (by simp)
  refine ⟨A, F, hF, ?_, hSimple, hFix, hMove, hKeep, ?_⟩
  · intro j hj x hx
    have hJ : x ∈ J := ⟨(ht.monotone (Nat.zero_le _)).trans hx.1,
      hx.2.trans (ht.monotone (Nat.succ_le_succ hj))⟩
    have h₀ : Q 0 x = a (W 0) j x := by
      change P (0, x) = a (W 0) j x
      rw [hPoly j hj 0 x hx]
      dsimp only [a]
      rw [hW0 j, hW0 (j + 1)]
    have h₁ : Q 1 x = a (W m) j x := by
      change P (1, x) = a (W m) j x
      rw [hPoly j hj 1 x hx]
      dsimp only [a]
      rw [hWm j, hWm (j + 1)]
    have hClose₀ := hClose (0 : unitInterval) x hJ
    have hClose₁ := hClose (1 : unitInterval) x hJ
    rw [h₀] at hClose₀
    rw [h₁] at hClose₁
    exact ⟨hClose₀, hClose₁⟩
  · intro r hLevelW
    exact hLevel r (fun i hi => by rw [hWm]; exact hLevelW i hi)


/-- Realize the finite rounded vertex schedule on its original cut. -/
theorem exists_actual_cut_motion_of_finite_fermi_vertex_schedule
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (W : ℕ → ℕ → ℂ) (m : ℕ) (hm : 0 < m)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i)
    (hTail : ∀ j ∈ ({0, 1, n, n+1} : Set ℕ), ∀ i ≤ m, W i j = W 0 j)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let e := originalFermiSecantChart frame
    let J := Icc (t 0) (t (n + 1))
    let a (w : ℕ → ℂ) (j : ℕ) (x : ℝ) :=
      w j + (x - t j) • ((t (j + 1) - t j)⁻¹ • (w (j + 1) - w j))
    (∀ i < m, ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ p : ℝ → ℂ, InjOn p J ∧ MapsTo p J (e '' V) ∧
        ∀ j ≤ n, EqOn p (a (fun k => W i k + s • (W (i + 1) k - W i k)) j)
          (Icc (t j) (t (j + 1)))) →
    ∃ (A : CompactCutIsotopy Γ C) (F : ℝ × ℝ → ℂ), ContDiff ℝ ∞ F ∧
      (∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j + 1)),
        ‖F (0, x) - a (W 0) j x‖ ≤ η ∧ ‖F (1, x) - a (W m) j x‖ ≤ η) ∧
      (∀ (s : unitInterval), InjOn (fun x => F (s.val, x)) J) ∧
      (∀ u x, x ∉ OrbitSurface.projection Γ '' V → A.map u x = x) ∧
      (∀ x ∈ J, A.coverLift (1, e.symm (F (0, x))) = e.symm (F (1, x))) ∧
      ∀ (u : unitInterval) z, z ∈ fixed → A.coverLift (u, z) = z := by
  dsimp only
  intro hStage
  obtain ⟨A,F,hF,hClose,hSimple,hFix,hMove,hKeep,_⟩ := exists_actual_cut_motion_of_finite_fermi_vertex_schedule_with_terminal_level
    V hV hInj hInside frame t ht n hn W m hm hd hη hGap hTail fixed hFixed hStage
  exact ⟨A,F,hF,hClose,hSimple,hFix,hMove,hKeep⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! Realize the actual finite ear schedule in a common injective
Fermi sheet, with original cut and covering motions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Function Set Schoenflies
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

private theorem complex_time_lineMap (p q : ℂ) (s : ℝ) :
    AffineMap.lineMap p q s = p+s • (q-p) := by
  rw [AffineMap.lineMap_apply_module]
  module

private theorem complex_rescaled_time_lineMap (p q : ℂ) (x a b : ℝ) :
    AffineMap.lineMap p q ((x-a)/(b-a)) = p+(x-a) • ((b-a)⁻¹ • (q-p)) := by
  rw [complex_time_lineMap,smul_smul,div_eq_mul_inv]

/-- The geometric ear induction itself supplies the safe finite phases,
so the original physical cut motion needs only a timed Fermi polygon,
the original sheet and fixed curve lifts disjoint from its projection. -/
theorem exists_actual_cut_motion_of_timed_fermi_polygon_to_base_chord_with_terminal_level
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (P : PolygonWithBase) (hGP : ClosedPolygon.AllTriplesNoncollinear P.polygon)
    (PArc : TimedPolygonArc t n P)
    (hFirst : 1 ≤ PArc.slots 0) (hLast : PArc.slots (P.size+2) ≤ n)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let e := originalFermiSecantChart frame
    let J := Icc (t 0) (t (n+1))
    let a := t (PArc.slots 0)
    let b := t (PArc.slots (P.size+2))
    MapsTo PArc.arc J (e '' V) →
    closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' (e '' V) →
    ∃ (q : ℝ → ℂ) (A : CompactCutIsotopy Γ C) (F : ℝ × ℝ → ℂ), ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-PArc.arc x‖ ≤ η ∧ ‖F (1,x)-q x‖ ≤ η) ∧
      (∀ x ∈ Icc a b, q x = AffineMap.lineMap (PArc.arc a) (PArc.arc b) ((x-a)/(b-a))) ∧
      (∀ x, x ∉ Ioo a b → q x = PArc.arc x) ∧
      (∀ (s : unitInterval), InjOn (fun x => F (s.val,x)) J) ∧
      (∀ u x, x ∉ OrbitSurface.projection Γ '' V → A.map u x = x) ∧
      (∀ x ∈ J, A.coverLift (1,e.symm (F (0,x))) = e.symm (F (1,x))) ∧
      (∀ (u : unitInterval) z, z ∈ fixed → A.coverLift (u,z) = z) ∧
      ∀ r : ℝ, (∀ x ∈ J, x ∉ Ioo a b → (PArc.arc x).im = r) →
        ∀ x ∈ J, A.coverLift (1,e.symm (F (0,x))) =
          frame • WP.V5.Stage1.FermiCollar.fermiPoint r (F (1,x)).re := by
  let e := originalFermiSecantChart frame
  let J := Icc (t 0) (t (n+1))
  let a := t (PArc.slots 0)
  let b := t (PArc.slots (P.size+2))
  dsimp only
  intro hArc hPolygon
  obtain ⟨q,W,hSteps,hChord,hOff⟩ :=
    exists_timed_polygon_base_chord t ht n (e '' V) P hGP PArc hArc hPolygon
  let w (i j : ℕ) := W.arcs i (t j)
  have hTail (j : ℕ) (hj : j ∈ ({0,1,n,n+1} : Set ℕ)) (i : ℕ) (hi : i ≤ W.steps) :
      w i j = w 0 j := by
    have hJ : t j ∉ Ioo a b := by
      rcases hj with h | h | h | h
      · exact fun h' => h'.1.not_ge (ht.monotone (by rw [h]; omega))
      · exact fun h' => h'.1.not_ge (ht.monotone (h ▸ hFirst))
      · exact fun h' => h'.2.not_ge (ht.monotone (h.symm ▸ hLast))
      · exact fun h' => h'.2.not_ge (ht.monotone (by rw [h]; omega))
    change W.arcs i (t j) = W.arcs 0 (t j)
    rw [W.start]
    exact W.fixed i hi hJ
  obtain ⟨A,F,hF,hClose,hSimple,hFix,hMove,hKeep,hLevel⟩ :=
    exists_actual_cut_motion_of_finite_fermi_vertex_schedule_with_terminal_level
      V hV hInj hInside frame t ht n hn w W.steps hSteps hd hη hGap hTail fixed hFixed
      (fun i hi s hs => by
        obtain ⟨g,hg,hMaps,hCell⟩ := W.safe i hi s hs
        refine ⟨g,hg,hMaps,?_⟩
        intro j hj x hx
        rw [hCell j hj x hx,complex_rescaled_time_lineMap,complex_time_lineMap,complex_time_lineMap])
  refine ⟨q,A,F,hF,?_,hChord,hOff,hSimple,hFix,hMove,hKeep,?_⟩
  · intro x hx
    obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    have hN : j ≤ n := by omega
    have hStart := PArc.fineCell j hN x hx'
    have hFinish := hClose j hN x hx'
    dsimp only [w] at hFinish
    rw [W.start,W.finish,←complex_rescaled_time_lineMap,←complex_rescaled_time_lineMap,←hStart] at hFinish
    have hEnd : q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
      have hOutside (hOut : Disjoint (Icc (t j) (t (j+1))) (Ioo a b)) :
          q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
        have hTime : t j ≤ t (j+1) := (ht (Nat.lt_succ_self _)).le
        have ho : ∀ y ∈ Icc (t j) (t (j+1)), y ∉ Ioo a b :=
          fun y hy hz => disjoint_left.mp hOut hy hz
        rw [hOff x (ho x hx'),hOff (t j) (ho _ ⟨le_rfl,hTime⟩),
          hOff (t (j+1)) (ho _ ⟨hTime,le_rfl⟩)]
        exact hStart
      by_cases hl : j < PArc.slots 0
      · apply hOutside
        exact disjoint_left.mpr (fun y hy hz => hz.1.not_ge (hy.2.trans (ht.monotone (by omega))))
      by_cases hr : PArc.slots (P.size+2) ≤ j
      · apply hOutside
        exact disjoint_left.mpr (fun y hy hz => hz.2.not_ge ((ht.monotone hr).trans hy.1))
      have hab : a < b := ht (PArc.strictSlots (by omega))
      exact affine_time_formula_on_subinterval q (PArc.arc a) (PArc.arc b) hab
        (ht (Nat.lt_succ_self j)) (ht.monotone (by omega)) (ht.monotone (by omega)) hChord x hx'
    rwa [←hEnd] at hFinish
  · intro r hTailLevel x hx
    have hab : a < b := ht (PArc.strictSlots (by omega))
    have ha : a ∈ J := ⟨ht.monotone (Nat.zero_le _),ht.monotone
      ((PArc.strictSlots.monotone (show 0 ≤ P.size+2 by omega)).trans (hLast.trans (Nat.le_succ _)))⟩
    have hb : b ∈ J := ⟨ht.monotone (Nat.zero_le _),ht.monotone (hLast.trans (Nat.le_succ _))⟩
    have haLevel : (PArc.arc a).im = r := hTailLevel a ha (fun h => h.1.false)
    have hbLevel : (PArc.arc b).im = r := hTailLevel b hb (fun h => h.2.false)
    change (PArc.arc (t (PArc.slots 0))).im = r at haLevel
    change (PArc.arc (t (PArc.slots (P.size+2)))).im = r at hbLevel
    have hVertex (i : ℕ) (hi : i ≤ n+1) : (w W.steps i).im = r := by
      change (W.arcs W.steps (t i)).im = r
      rw [W.finish]
      have hiJ : t i ∈ J := ⟨ht.monotone (Nat.zero_le _),ht.monotone hi⟩
      by_cases him : t i ∈ Ioo a b
      · rw [hChord (t i) (Ioo_subset_Icc_self him),complex_time_lineMap]
        simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
          Complex.sub_im,haLevel,hbLevel,sub_self,mul_zero,zero_mul,add_zero]
      · rw [hOff (t i) him]
        exact hTailLevel (t i) hiJ him
    have hIm : (F (1,x)).im = r := hLevel r hVertex x hx
    calc
      A.coverLift (1,e.symm (F (0,x))) = e.symm (F (1,x)) := hMove x hx
      _ = frame • WP.V5.Stage1.FermiCollar.fermiPoint r (F (1,x)).re := by
        apply e.injective
        rw [e.apply_symm_apply,originalFermiSecantChart_point]
        exact Complex.ext rfl hIm


/-- Realize the original timed ear motion to its polygonal base chord. -/
theorem exists_actual_cut_motion_of_timed_fermi_polygon_to_base_chord
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (P : PolygonWithBase) (hGP : ClosedPolygon.AllTriplesNoncollinear P.polygon)
    (PArc : TimedPolygonArc t n P)
    (hFirst : 1 ≤ PArc.slots 0) (hLast : PArc.slots (P.size+2) ≤ n)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let e := originalFermiSecantChart frame
    let J := Icc (t 0) (t (n+1))
    let a := t (PArc.slots 0)
    let b := t (PArc.slots (P.size+2))
    MapsTo PArc.arc J (e '' V) →
    closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' (e '' V) →
    ∃ (q : ℝ → ℂ) (A : CompactCutIsotopy Γ C) (F : ℝ × ℝ → ℂ), ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-PArc.arc x‖ ≤ η ∧ ‖F (1,x)-q x‖ ≤ η) ∧
      (∀ x ∈ Icc a b, q x = AffineMap.lineMap (PArc.arc a) (PArc.arc b) ((x-a)/(b-a))) ∧
      (∀ x, x ∉ Ioo a b → q x = PArc.arc x) ∧
      (∀ (s : unitInterval), InjOn (fun x => F (s.val,x)) J) ∧
      (∀ u x, x ∉ OrbitSurface.projection Γ '' V → A.map u x = x) ∧
      (∀ x ∈ J, A.coverLift (1,e.symm (F (0,x))) = e.symm (F (1,x))) ∧
      ∀ (u : unitInterval) z, z ∈ fixed → A.coverLift (u,z) = z := by
  dsimp only
  intro hArc hPolygon
  obtain ⟨q,A,F,hF,hClose,hChord,hOff,hSimple,hFix,hMove,hKeep,_⟩ := exists_actual_cut_motion_of_timed_fermi_polygon_to_base_chord_with_terminal_level
    V hV hInj hInside frame t ht n hn P hGP PArc hFirst hLast hd hη hGap fixed hFixed hArc hPolygon
  exact ⟨q,A,F,hF,hClose,hChord,hOff,hSimple,hFix,hMove,hKeep⟩


end WP.Spectral.RelativeGeodesic

end
