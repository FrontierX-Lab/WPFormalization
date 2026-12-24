import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth neighborhoods for an actual lifted interface and its local radial
inverse. The lift is kept fixed after selecting the neighborhood. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter Metric _root_.Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar

/-- A single local inverse is smooth on a neighborhood when the original
scalar function is smooth at every point of a neighborhood. -/
theorem exists_smooth_local_inverse_neighborhood {d : ℝ → ℝ} {t : ℝ}
    (hSmooth : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (⊤ : ℕ∞) d s)
    (hDeriv : deriv d t ≠ 0) :
    ∃ inv : ℝ → ℝ, inv (d t) = t ∧
      (∀ᶠ s in 𝓝 t, inv (d s) = s) ∧
      (∀ᶠ u in 𝓝 (d t), d (inv u) = u ∧ ContDiffAt ℝ (⊤ : ℕ∞) inv u) := by
  have ht := hSmooth.self_of_nhds
  have ht' := (ht.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hDeriv
  let e := ht.toOpenPartialHomeomorph d ht' (by simp)
  have hs : t ∈ e.source := ht.mem_toOpenPartialHomeomorph_source ht' (by simp)
  have hu : d t ∈ e.target := e.map_source hs
  have hderivC : ContinuousAt (deriv d) t := (ht.derivWithin (m := 0) (by simp)).continuousAt
  have hNe : ∀ᶠ s in 𝓝 t, deriv d s ≠ 0 :=
    hderivC (isClosed_singleton.isOpen_compl.mem_nhds (show deriv d t ∉ ({0} : Set ℝ) from hDeriv))
  have hp : Tendsto e.symm (𝓝 (d t)) (𝓝 t) := e.tendsto_symm hs
  refine ⟨e.symm, e.left_inv hs, e.eventually_left_inverse hs, ?_⟩
  filter_upwards [e.open_target.mem_nhds hu, hp.eventually hSmooth, hp.eventually hNe]
    with u hu hd hd'
  exact ⟨e.right_inv hu, e.contDiffAt_symm_deriv hd' hu
    (hd.differentiableAt (by simp)).hasDerivAt hd⟩

/-- A smooth real germ on a neighborhood has a globally smooth
representative that agrees on a smaller neighborhood. -/
theorem exists_global_smooth_real_germ {g : ℝ → ℝ} {r : ℝ}
    (hg : ∀ᶠ u in 𝓝 r, ContDiffAt ℝ (⊤ : ℕ∞) g u) :
    ∃ G : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧ g =ᶠ[𝓝 r] G := by
  obtain ⟨d, hd, hRadius⟩ := Metric.mem_nhds_iff.mp hg
  let b : ContDiffBump r := ⟨d / 4, d / 2, by positivity, by linarith⟩
  let G (u : ℝ) := b u * g u
  refine ⟨G, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro u
    by_cases hu : u ∈ ball r d
    · exact (b.contDiff.contDiffAt).mul (hRadius hu)
    · have hu' : u ∈ (closedBall r b.rOut)ᶜ := by
        have huD : d ≤ dist u r := not_lt.mp hu
        exact not_le.mpr (by change d / 2 < dist u r; linarith)
      have hZero : G =ᶠ[𝓝 u] (fun _ => 0) := by
        have hAway : ∀ᶠ v in 𝓝 u, v ∈ (closedBall r b.rOut)ᶜ :=
          isClosed_closedBall.isOpen_compl.mem_nhds hu'
        filter_upwards [hAway] with v hv
        have hv' : b.rOut ≤ dist v r := le_of_lt (not_le.mp hv)
        change b v * g v = 0
        rw [b.zero_of_le_dist hv', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hZero
  · filter_upwards [b.eventuallyEq_one] with u hu
    change g u = b u * g u
    rw [show b u = 1 from hu, one_mul]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Two continuous lifts of the same orbit-curve germ differ by one fixed
element of the deck group. -/
theorem orbit_curve_lifts_eventually_eq_translate
    (p : ℝ → OrbitSurface Γ) (t : ℝ) {u q : ℝ → ℍ}
    (hu : p =ᶠ[𝓝 t] OrbitSurface.projection Γ ∘ u)
    (hq : p =ᶠ[𝓝 t] OrbitSurface.projection Γ ∘ q)
    (huC : ContinuousAt u t) (hqC : ContinuousAt q t) :
    ∃ γ : Γ, (fun a => γ • u a) =ᶠ[𝓝 t] q := by
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ (u t) (q t)).mp
    (hu.eq_of_nhds.symm.trans hq.eq_of_nhds)
  obtain ⟨ρ, hρ, hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ (q t)
  have hqBall : ∀ᶠ a in 𝓝 t, q a ∈ ball (q t) ρ := hqC (ball_mem_nhds _ hρ)
  have huBall : ∀ᶠ a in 𝓝 t, γ • u a ∈ ball (q t) ρ :=
    ((continuous_const_smul γ).continuousAt.comp huC)
      (hγ.symm ▸ ball_mem_nhds (q t) hρ)
  refine ⟨γ, ?_⟩
  filter_upwards [hu, hq, hqBall, huBall] with a ha hqa hqb hub
  have he : OrbitSurface.projection Γ (γ • u a) = OrbitSurface.projection Γ (q a) :=
    (OrbitSurface.projection_smul Γ γ (u a)).trans (ha.symm.trans hqa)
  exact congrArg Subtype.val
    (hIso.injective (show OrbitSurface.projection Γ (⟨γ • u a, hub⟩ :
      ball (q t) ρ).val = OrbitSurface.projection Γ (⟨q a, hqb⟩ :
      ball (q t) ρ).val from he))

/-- The immersion of an actual orbit-curved germ is detected by any one
of its continuous lifts. -/
theorem regularOrbitCurveAt_lift_deriv_ne_zero
    (p : ℝ → OrbitSurface Γ) (t : ℝ) (hReg : regularOrbitCurveAt Γ p t)
    {q : ℝ → ℍ} (hq : p =ᶠ[𝓝 t] OrbitSurface.projection Γ ∘ q)
    (hqC : ContinuousAt q t) : deriv (fun a => (q a : ℂ)) t ≠ 0 := by
  obtain ⟨u, hu, huSmooth, huImmersion⟩ := hReg
  have huC : ContinuousAt u t :=
    UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr huSmooth.continuousAt
  obtain ⟨γ, hEq⟩ := orbit_curve_lifts_eventually_eq_translate Γ p t hu hq huC hqC
  have hEq' : (fun a => (((γ : SL(2, ℝ)) • u a : ℍ) : ℂ)) =ᶠ[𝓝 t]
      (fun a => (q a : ℂ)) := hEq.mono fun a ha => congrArg UpperHalfPlane.coe ha
  rw [← hEq'.deriv_eq]
  exact deriv_ne_zero_moebius_curve (γ : SL(2, ℝ)) huSmooth huImmersion

/-- A regular orbit curve on a neighborhood has one fixed upper-half-plane
lift which is smooth throughout a possibly smaller neighborhood. -/
theorem regularOrbitCurve_smooth_lift_near (p : ℝ → OrbitSurface Γ) (t : ℝ)
    (hReg : ∀ᶠ s in 𝓝 t, regularOrbitCurveAt Γ p s) :
    ∃ q : ℝ → ℍ, p =ᶠ[𝓝 t] OrbitSurface.projection Γ ∘ q ∧
      ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (q u : ℂ)) s := by
  obtain ⟨q, hq, hSmooth, _⟩ := hReg.self_of_nhds
  obtain ⟨V, hV, hC1⟩ := hSmooth.contDiffOn (m := 1) (by simp) (by simp)
  have hVN : ∀ᶠ s in 𝓝 t, s ∈ V ∧ p s = OrbitSurface.projection Γ (q s) := (show ∀ᶠ s in 𝓝 t, s ∈ V from hV).and hq
  obtain ⟨W, hWSub, hW, hWt⟩ := _root_.mem_nhds_iff.mp hVN
  refine ⟨q, hq, ?_⟩
  filter_upwards [hReg, hW.mem_nhds hWt] with s hs hsW
  obtain ⟨u, hu, huSmooth, _⟩ := hs
  have hqC : ContinuousAt q s :=
    UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr
      (((hC1.mono (fun _ hx => (hWSub hx).1)) s hsW).continuousWithinAt.continuousAt
        (hW.mem_nhds hsW))
  have huC : ContinuousAt u s :=
    UpperHalfPlane.isEmbedding_coe.isInducing.continuousAt_iff.mpr huSmooth.continuousAt
  have hqProj : p =ᶠ[𝓝 s] OrbitSurface.projection Γ ∘ q :=
    (show ∀ᶠ a in 𝓝 s, a ∈ W from hW.mem_nhds hsW).mono fun _ hx => (hWSub hx).2
  obtain ⟨γ, hEq⟩ :=
    orbit_curve_lifts_eventually_eq_translate Γ p s hu hqProj huC hqC
  have hEq' : (fun a => (((γ : SL(2, ℝ)) • u a : ℍ) : ℂ)) =ᶠ[𝓝 s]
      (fun a => (q a : ℂ)) := hEq.mono fun a ha => congrArg UpperHalfPlane.coe ha
  exact (contDiffAt_moebius_curve (γ : SL(2, ℝ)) huSmooth).congr_of_eventuallyEq hEq'.symm

/-- The literal upstairs Fermi map is smooth as a complex-valued function
of its two real physical coordinates. -/
theorem contDiff_actual_fermi_lift (A : SL(2, ℝ)) (ell : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ => ((A • fermiPoint q.1 (ell * q.2) : ℍ) : ℂ)) := by
  have hC : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Real.cosh q.1) :=
    Real.contDiff_cosh.comp contDiff_fst
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Real.sinh q.1) :=
    Real.contDiff_sinh.comp contDiff_fst
  have hE : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Real.exp (ell * q.2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
  have hNZ (q : ℝ × ℝ) : Real.cosh q.1 ≠ 0 := (Real.cosh_pos _).ne'
  have hBase : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (fermiPoint q.1 (ell * q.2) : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (((hE.mul hS).div hC hNZ).prodMk (hE.div hC hNZ))
  exact contDiff_iff_contDiffAt.mpr fun q => contDiffAt_moebius_curve A (hBase.contDiffAt (x := q))

/-- A real smooth inverse to the two upstairs Fermi coordinates is
defined near every point of the upper half plane in the ambient complex plane. -/
theorem actual_fermi_lift_smooth_inverse (A : SL(2, ℝ)) (ell : ℝ) (hEll : ell ≠ 0) :
    ∃ χ : ℂ → ℝ × ℝ,
      (∀ q : ℝ × ℝ, χ ((A • fermiPoint q.1 (ell * q.2) : ℍ) : ℂ) = q) ∧
      ∀ z : ℍ, ContDiffAt ℝ (⊤ : ℕ∞) χ (z : ℂ) := by
  let M := Matrix.SpecialLinearGroup.mapGL ℝ A⁻¹
  let w := moebiusComplex M
  let b (z : ℂ) := Real.arsinh ((w z).re / (w z).im)
  let χ (z : ℂ) := (b z, (Real.log (w z).im + Real.log (Real.cosh (b z))) / ell)
  have hCoords (z : ℍ) :
      ((w (z : ℂ)).re, (w (z : ℂ)).im) = ((A⁻¹ • z).re, (A⁻¹ • z).im) := by
    change Complex.equivRealProdCLM
      (↑(M • UpperHalfPlane.ofComplex (z : ℂ)) : ℂ) = _
    rw [UpperHalfPlane.ofComplex_apply]
    rfl
  have hχ (z : ℍ) : χ z = ((fermiCoordinates (A⁻¹ • z)).1,
      (fermiCoordinates (A⁻¹ • z)).2 / ell) := by
    have hRe := congrArg Prod.fst (hCoords z)
    have hIm := congrArg Prod.snd (hCoords z)
    dsimp only [χ, b]
    rw [show (w (z : ℂ)).re = (A⁻¹ • z).re from hRe,
      show (w (z : ℂ)).im = (A⁻¹ • z).im from hIm]
    rfl
  refine ⟨χ, ?_, ?_⟩
  · intro q
    rw [hχ, inv_smul_smul, fermiCoordinates_point]
    exact Prod.ext rfl (mul_div_cancel_left₀ _ hEll)
  · intro z
    have hDet : 0 < M.val.det := by simp [M]
    have hm : ContDiffAt ℝ (⊤ : ℕ∞) w (z : ℂ) :=
      ((UpperHalfPlane.analyticAt_smul hDet z).contDiffAt
        (n := (⊤ : ℕ∞))).restrict_scalars ℝ
    have hRe := (Complex.reCLM.contDiff.contDiffAt).comp (z : ℂ) hm
    have hIm := (Complex.imCLM.contDiff.contDiffAt).comp (z : ℂ) hm
    have hy : (w (z : ℂ)).im ≠ 0 := by
      rw [show (w (z : ℂ)).im = (A⁻¹ • z).im from congrArg Prod.snd (hCoords z)]
      exact (A⁻¹ • z).im_pos.ne'
    have hb : ContDiffAt ℝ (⊤ : ℕ∞) b (z : ℂ) := (hRe.div hIm hy).arsinh
    exact hb.prodMk (((hIm.log hy).add (hb.cosh.log (Real.cosh_pos _).ne')).div_const _)

end WP.Spectral.RelativeGeodesic
