import Math.Analysis.RoundedSecantArc
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularArcMotion

/-! Actual motion to relative rounded secants in the original physical Fermi frame. -/

/-! The actual ambient cut preparation can be made with secants in
a prescribed smooth global plane chart of the upper half-plane. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- A sufficiently fine rounding of the exact chart secants of the
original arc is realized by a compactly supported motion of the
original cut, with the stated exact original covering lift. -/
theorem exists_actual_cut_motion_to_chart_relative_rounded_secants
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) {a c d b : ℝ}
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (hSimple : InjOn q (Icc a b))
    (hReg : ∀ t ∈ Icc a b, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hQ : q '' Icc a b ⊆ V)
    (e : ℍ ≃ₜ ℂ) (heq : ContDiff ℝ ∞ (e ∘ q))
    (heInv : ContDiff ℝ ∞ (fun z : ℂ => (e.symm z : ℂ)))
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    ∃ (A : CompactCutIsotopy Γ C) (n : ℕ) (t : ℕ → ℝ) (r : ℝ) (g : ℝ → ℂ)
      (σ : ℝ → ℍ),
      0 < r ∧ StrictMono t ∧ t 0 = a ∧ t (n + 1) = b ∧
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ (fun x => (σ x : ℂ)) ∧
      (∀ i ≤ n + 1, g (t i) = e (q (t i))) ∧
      (∀ i ≤ n, ∀ x ∈ Icc (t i + r) (t (i + 1) - r),
        g x = e (q (t i)) + (x - t i) •
          ((t (i + 1) - t i)⁻¹ • (e (q (t (i + 1))) - e (q (t i))))) ∧
      EqOn σ q (Ioo a b)ᶜ ∧ (∀ x ∈ Icc c d, e (σ x) = g x) ∧
      (∀ t x, x ∉ OrbitSurface.projection Γ '' V → A.map t x = x) ∧
      (∀ x ∈ Icc a b, A.coverLift (1, q x) = σ x) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  obtain ⟨ε, hε, hMotion⟩ := exists_actual_compact_cut_motion_of_C1_close_arc
    V hV hInj hInside q hq hSimple hReg hQ fixed hFixed
  let u := e ∘ q
  let E (z : ℂ) := (e.symm z : ℂ)
  have hEU : E ∘ u = fun x => (q x : ℂ) := by funext x; simp [E, u]
  obtain ⟨η, hη, hEst⟩ := exists_small_chart_error_of_C1_close E u heq
    univ isOpen_univ (fun z _ => heInv.contDiffAt (x := z)) (subset_univ _) hε
  obtain ⟨n, t, r, g, Q, hr, ht, ha, hb, hg, hSmooth, hSample, hAffine, hOut, hIn, hNear⟩ :=
    exists_relative_C1_close_rounded_secants u heq hac hcd hdb hη
  let σ (x : ℝ) := e.symm (Q x)
  have hσSmooth : ContDiff ℝ ∞ (fun x => (σ x : ℂ)) := heInv.comp hSmooth
  have hσOut : EqOn σ q (Ioo a b)ᶜ := by
    intro x hx
    dsimp only [σ]
    rw [hOut hx]
    exact e.symm_apply_apply _
  have hσOut' : EqOn σ q (Icc a b)ᶜ := fun _ hx => hσOut (fun hi => hx (Ioo_subset_Icc_self hi))
  have hOut' : EqOn Q u (Icc a b)ᶜ := fun _ hx => hOut (fun hi => hx (Ioo_subset_Icc_self hi))
  obtain ⟨_, _, hBound⟩ := hEst Q hSmooth hOut' hNear
  have hBound' (x : ℝ) :
      ‖(σ x : ℂ) - (q x : ℂ)‖ ≤ ε ∧
        ‖deriv (fun t => (σ t : ℂ)) x - deriv (fun t => (q t : ℂ)) x‖ ≤ ε := by
    have he : (fun y => E (Q y) - E (u y)) = (fun y => (σ y : ℂ)) - fun y => (q y : ℂ) := by
      funext y
      change E (Q y) - (E ∘ u) y = _
      rw [hEU]
      rfl
    have h := hBound x
    change ‖(fun y => E (Q y) - E (u y)) x‖ ≤ ε ∧
      ‖deriv (fun y => E (Q y) - E (u y)) x‖ ≤ ε at h
    rw [he] at h
    have hDeriv := (HasDerivAt.sub (hσSmooth.differentiable (by simp) x).hasDerivAt
      (hq.differentiable (by simp) x).hasDerivAt).deriv
    rw [hDeriv] at h
    exact h
  obtain ⟨A, hAFix, hMove, hKeep⟩ := hMotion σ hσSmooth hσOut' fun x _ => hBound' x
  refine ⟨A, n, t, r, g, σ, hr, ht, ha, hb, hg, hσSmooth, hSample, hAffine, hσOut, ?_,
    hAFix, hMove, hKeep⟩
  intro x hx
  exact (e.apply_symm_apply _).trans (hIn hx)

end WP.Spectral.RelativeGeodesic

end

/-! Smoothly rounded secants in the physical Fermi plane of the chosen
original SL frame, realized by actual motion of the cut. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.FilledWeightCocycle

namespace WP.Spectral.RelativeGeodesic

/-- The real and imaginary coordinates are the physical longitudinal
and radial coordinates in the given original SL frame. -/
def originalFermiSecantChart (frame : SL(2, ℝ)) : ℍ ≃ₜ ℂ :=
  (((Homeomorph.smul frame⁻¹).trans fermiChart).trans
    (Homeomorph.prodComm ℝ ℝ)).trans Complex.equivRealProdCLM.symm.toHomeomorph

theorem originalFermiSecantChart_point (frame : SL(2, ℝ)) (r s : ℝ) :
    originalFermiSecantChart frame (frame • fermiPoint r s) = (⟨s, r⟩ : ℂ) := by
  change Complex.equivRealProdCLM.symm
    ((fermiCoordinates (frame⁻¹ • (frame • fermiPoint r s))).2,
      (fermiCoordinates (frame⁻¹ • (frame • fermiPoint r s))).1) = _
  rw [inv_smul_smul, fermiCoordinates_point]
  rfl

private theorem originalFermiSecantChart_contDiffAt_translate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SL(2, ℝ)) {q : E → ℍ} {x : E}
    (hq : ContDiffAt ℝ ∞ (fun t => (q t : ℂ)) x) :
    ContDiffAt ℝ ∞ (fun t => ((A • q t : ℍ) : ℂ)) x := by
  have ha : AnalyticAt ℂ (mobiusComplex A) (q x : ℂ) :=
    UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp) (q x)
  have hA : ContDiffAt ℂ ∞ (mobiusComplex A) (q x : ℂ) := ha.contDiffAt
  simpa only [Function.comp_def, mobiusComplex, UpperHalfPlane.ofComplex_apply] using
    ((hA.restrict_scalars ℝ).comp x hq)

theorem originalFermiSecantChart_contDiff_curve
    (frame : SL(2, ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) :
    ContDiff ℝ ∞ (originalFermiSecantChart frame ∘ q) := by
  let Q (t : ℝ) := frame⁻¹ • q t
  have hQ : ContDiff ℝ ∞ (fun t => (Q t : ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun t => originalFermiSecantChart_contDiffAt_translate frame⁻¹ (hq.contDiffAt (x := t))
  have hRe : ContDiff ℝ ∞ (fun t => (Q t).re) := Complex.reCLM.contDiff.comp hQ
  have hIm : ContDiff ℝ ∞ (fun t => (Q t).im) := Complex.imCLM.contDiff.comp hQ
  let r (t : ℝ) := (fermiCoordinates (Q t)).1
  let s (t : ℝ) := (fermiCoordinates (Q t)).2
  have hr : ContDiff ℝ ∞ r :=
    Real.contDiff_arsinh.comp (hRe.div hIm (fun t => (Q t).im_ne_zero))
  have hs : ContDiff ℝ ∞ s :=
    (hIm.log (fun t => (Q t).im_ne_zero)).add
      ((Real.contDiff_cosh.comp hr).log (fun t => (Real.cosh_pos (r t)).ne'))
  exact Complex.equivRealProdCLM.symm.contDiff.comp (hs.prodMk hr)

theorem originalFermiSecantChart_contDiff_inverse (frame : SL(2, ℝ)) :
    ContDiff ℝ ∞ (fun z : ℂ => ((originalFermiSecantChart frame).symm z : ℂ)) := by
  have hCos : ContDiff ℝ ∞ (fun z : ℂ => Real.cosh z.im) :=
    Real.contDiff_cosh.comp Complex.imCLM.contDiff
  have hSin : ContDiff ℝ ∞ (fun z : ℂ => Real.sinh z.im) :=
    Real.contDiff_sinh.comp Complex.imCLM.contDiff
  have hExp : ContDiff ℝ ∞ (fun z : ℂ => Real.exp z.re) :=
    Real.contDiff_exp.comp Complex.reCLM.contDiff
  have hRe := (hExp.mul hSin).div hCos (fun z => (Real.cosh_pos z.im).ne')
  have hIm := hExp.div hCos (fun z => (Real.cosh_pos z.im).ne')
  let Q (z : ℂ) := fermiPoint z.im z.re
  have hQ : ContDiff ℝ ∞ (fun z => (Q z : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hRe.prodMk hIm)
  have hF : (fun z : ℂ => (originalFermiSecantChart frame).symm z) = fun z => frame • Q z := by
    funext z
    apply (originalFermiSecantChart frame).injective
    rw [Homeomorph.apply_symm_apply, originalFermiSecantChart_point]
  rw [show (fun z : ℂ => ((originalFermiSecantChart frame).symm z : ℂ)) =
      fun z : ℂ => ((frame • Q z : ℍ) : ℂ) by funext z; exact congrArg ((↑) : ℍ → ℂ) (congrFun hF z)]
  exact contDiff_iff_contDiffAt.mpr fun t => originalFermiSecantChart_contDiffAt_translate frame (hQ.contDiffAt (x := t))

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- On the physical Fermi chart of the given original frame, the actual
old lift can be moved to its smoothly rounded secants. The horizontal
rail at radius ρ is literal in these same coordinates. -/
theorem exists_actual_cut_motion_to_fermi_relative_rounded_secants
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (frame : SL(2, ℝ)) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) {a c d b : ℝ}
    (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    (hSimple : InjOn q (Icc a b))
    (hReg : ∀ t ∈ Icc a b, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hQ : q '' Icc a b ⊆ V)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    let e := originalFermiSecantChart frame
    ∃ (A : CompactCutIsotopy Γ C) (n : ℕ) (t : ℕ → ℝ) (r : ℝ) (g : ℝ → ℂ)
      (σ : ℝ → ℍ),
      0 < r ∧ StrictMono t ∧ t 0 = a ∧ t (n + 1) = b ∧
      ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ (fun x => (σ x : ℂ)) ∧
      (∀ i ≤ n + 1, g (t i) = e (q (t i))) ∧
      (∀ i ≤ n, ∀ x ∈ Icc (t i + r) (t (i + 1) - r),
        g x = e (q (t i)) + (x - t i) •
          ((t (i + 1) - t i)⁻¹ • (e (q (t (i + 1))) - e (q (t i))))) ∧
      EqOn σ q (Ioo a b)ᶜ ∧ (∀ x ∈ Icc c d, e (σ x) = g x) ∧
      (∀ t x, x ∉ OrbitSurface.projection Γ '' V → A.map t x = x) ∧
      (∀ x ∈ Icc a b, A.coverLift (1, q x) = σ x) ∧
      (∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z) ∧
      ∀ ρ s : ℝ, e (frame • fermiPoint ρ s) = (⟨s, ρ⟩ : ℂ) := by
  obtain ⟨A, n, t, r, g, σ, hr, ht, ha, hb, hg, hσ, hSample, hAffine, hOut, hIn, hFix, hMove, hKeep⟩ :=
    exists_actual_cut_motion_to_chart_relative_rounded_secants
      V hV hInj hInside q hq hac hcd hdb hSimple hReg hQ _ (originalFermiSecantChart_contDiff_curve frame q hq)
      (originalFermiSecantChart_contDiff_inverse frame) fixed hFixed
  exact ⟨A, n, t, r, g, σ, hr, ht, ha, hb, hg, hσ, hSample, hAffine, hOut, hIn, hFix, hMove, hKeep,
    originalFermiSecantChart_point frame⟩

end WP.Spectral.RelativeGeodesic

end
