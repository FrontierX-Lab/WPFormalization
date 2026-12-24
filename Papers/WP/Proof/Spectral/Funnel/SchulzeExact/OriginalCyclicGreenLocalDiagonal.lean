import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteCyclicGreenCutout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalInitialGreenReality

/-! The cutoff-localized original cyclic kernel's diagonal reads exactly
the identity and nonzero periods on the actual embedded end. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original Green regularized diagonal on the complete cyclic
quotient has its single identity value and every signed nonzero period. -/
theorem original_cyclic_regularized_green_diagonal
    (γ : Γ) (hPow : Function.Injective (fun n : ℤ => γ^n))
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ) (z : ℍ) :
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    let P := Function.update (fun u : ℝ =>
      freeHyperbolicGreenProfile (r : ℂ) u - freeHyperbolicGreenProfile (w : ℂ) u) 0 c
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    (orbitRegularizedGreenDifferenceKernel H P (OrbitSurface.projection H z)
      (OrbitSurface.projection H z)).re =
      c.re + ∑' n : {n : ℤ // n ≠ 0}, K (dist z (γ^(n : ℤ) • z)) := by
  intro H P K
  let A := (γ : SL(2, ℝ))
  let a (n : ℤ) : H := ⟨A^n,(Subgroup.zpowers A).zpow_mem (Subgroup.mem_zpowers A) n⟩
  have ha : Function.Bijective a := by
    constructor
    · intro n m he
      exact hPow (Subtype.ext (by simpa only [Subgroup.coe_zpow] using congrArg Subtype.val he))
    · intro b
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp b.property
      exact ⟨n,Subtype.ext hn⟩
  let e := Equiv.ofBijective a ha
  let δ (n : ℤ) := dist z (γ^n • z)
  let D (n : ℤ) := freeHyperbolicGreenProfile (r : ℂ) (δ n) -
    freeHyperbolicGreenProfile (w : ℂ) (δ n)
  have hD : Summable D :=
    ((actual_free_green_lift_abs_summable Γ r hr z z).comp_injective hPow).of_norm.sub
      ((actual_free_green_lift_abs_summable Γ w hw z z).comp_injective hPow).of_norm
  have hNonzero (n : ℤ) (hn : n ≠ 0) : δ n ≠ 0 := by
    intro he
    apply hn
    apply hPow
    change γ^n = γ^(0 : ℤ)
    rw [zpow_zero]
    exact IsCancelSMul.right_cancel _ _ z (by rw [one_smul]; exact (dist_eq_zero.mp he).symm)
  have hUpdate : (fun n => P (δ n)) = Function.update D 0 c := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [P,δ]
    · rw [Function.update_of_ne hn]
      exact Function.update_of_ne (hNonzero n hn) _ _
  have hS : Summable (fun n => P (δ n)) := by rw [hUpdate]; exact hD.update _ _
  have hR : Summable (fun n => (P (δ n)).re) := (Complex.reCLM.hasSum hS.hasSum).summable
  rw [orbit_regularized_green_difference_projection,← e.tsum_eq]
  change (∑' n : ℤ, P (δ n)).re = _
  change Complex.reCLM (∑' n : ℤ, P (δ n)) = _
  rw [Complex.reCLM.map_tsum hS]
  simp only [Complex.reCLM_apply]
  rw [← hR.tsum_subtype_add_tsum_subtype_compl ({0} : Set ℤ)]
  have hSingle : (∑' n : ({0} : Set ℤ), (P (δ n)).re) = (P (δ 0)).re :=
    tsum_singleton 0 (fun n => (P (δ n)).re)
  rw [hSingle]
  have hZero : P (δ 0) = c := by simp [P,δ]
  rw [hZero]
  congr 1
  apply tsum_congr
  intro n
  have hn : (n : ℤ) ≠ 0 := n.property
  have he : P (δ n) = D n := Function.update_of_ne (hNonzero n hn) _ _
  exact (congrArg Complex.re he).trans (Complex.sub_re _ _)

/-- The actual embedded local model diagonal has the identical free
identity and nonidentity cutout used in the original whole-surface trace. -/
theorem original_embedded_cyclic_green_weighted_diagonal
    (γ : Γ) (hPow : Function.Injective (fun n : ℤ => γ^n))
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (V : Set ℍ) (hV : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ h : Subgroup.zpowers γ, h • x = y)
    (χ : ℍ → ℝ) (χQ : OrbitSurface Γ → ℝ)
    (hOff : ∀ x ∉ V, χ x = 0) (hInv : ∀ h : Subgroup.zpowers γ, ∀ x, χ (h • x) = χ x)
    (hLocal : ∀ x ∈ V, χ x = χQ (OrbitSurface.projection Γ x))
    (hOffQ : ∀ q ∉ OrbitSurface.projection Γ '' V, χQ q = 0) (z : ℍ) :
    let H := Subgroup.zpowers γ
    let A := (γ : SL(2, ℝ))
    let L := Subgroup.zpowers A
    let P := Function.update (fun u : ℝ =>
      freeHyperbolicGreenProfile (r : ℂ) u - freeHyperbolicGreenProfile (w : ℂ) u) 0 c
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    let F (x : ℍ) := ∑' n : {n : ℤ // n ≠ 0}, K (dist x (γ^(n : ℤ) • x))
    let J (x : ℍ) := (orbitRegularizedGreenDifferenceKernel L P (OrbitSurface.projection L x)
      (OrbitSurface.projection L x)).re
    actualCyclicScalarPeriodization H (fun x => χ x ^ 2 * J x) z =
      c.re * χQ (OrbitSurface.projection Γ z) ^ 2 +
        actualCyclicScalarPeriodization H (fun x => χ x ^ 2 * F x) z := by
  intro H A L P K F J
  have hJ (x : ℍ) : J x = c.re + F x :=
    original_cyclic_regularized_green_diagonal γ hPow r w hr hw c x
  have hJInv (h : H) (x : ℍ) : J (h • x) = J x := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
    let b : L := ⟨((h : Γ) : SL(2, ℝ)),by
      rw [← hn,Subgroup.coe_zpow]
      exact L.zpow_mem (Subgroup.mem_zpowers A) n⟩
    have hπ : OrbitSurface.projection L (h • x) = OrbitSurface.projection L x :=
      OrbitSurface.projection_smul L b x
    dsimp only [J]
    rw [hπ]
  have hFInv (h : H) (x : ℍ) : F (h • x) = F x := by
    apply add_left_cancel (a := c.re)
    rw [← hJ,← hJ,hJInv]
  have hJRead := actual_embedded_cyclic_cutout_readout H V hV χ J hOff hInv hJInv z
  have hFRead := actual_embedded_cyclic_cutout_readout H V hV χ F hOff hInv hFInv z
  by_cases hz : OrbitSurface.projection Γ z ∈ OrbitSurface.projection Γ '' V
  · obtain ⟨x,hx,hxz⟩ := hz
    rw [hJRead.1 x hx hxz,hFRead.1 x hx hxz,hLocal x hx,hxz,hJ]
    ring
  · rw [hJRead.2 hz,hFRead.2 hz,hOffQ _ hz,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero,zero_add]

/-- The very same physical embedded cutoff reads the complex initial
diagonal, with the fixed continuous free identity value. -/
theorem original_embedded_cyclic_green_weighted_diagonal_complex
    (γ : Γ) (hPow : Function.Injective (fun n : ℤ => γ^n))
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (hCont : ContinuousOn (Function.update (fun u : ℝ =>
      freeHyperbolicGreenProfile (r : ℂ) u - freeHyperbolicGreenProfile (w : ℂ) u) 0 c) (Ici 0))
    (V : Set ℍ) (hV : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ h : Subgroup.zpowers γ, h • x = y)
    (χ : ℍ → ℝ) (χQ : OrbitSurface Γ → ℝ)
    (hOff : ∀ x ∉ V, χ x = 0) (hInv : ∀ h : Subgroup.zpowers γ, ∀ x, χ (h • x) = χ x)
    (hLocal : ∀ x ∈ V, χ x = χQ (OrbitSurface.projection Γ x))
    (hOffQ : ∀ q ∉ OrbitSurface.projection Γ '' V, χQ q = 0) (z : ℍ) :
    let H := Subgroup.zpowers γ
    let L := Subgroup.zpowers (γ : SL(2, ℝ))
    let P := Function.update (fun u : ℝ =>
      freeHyperbolicGreenProfile (r : ℂ) u - freeHyperbolicGreenProfile (w : ℂ) u) 0 c
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    let F (x : ℍ) := ∑' n : {n : ℤ // n ≠ 0}, K (dist x (γ^(n : ℤ) • x))
    let J (x : ℍ) := orbitRegularizedGreenDifferenceKernel L P (OrbitSurface.projection L x)
      (OrbitSurface.projection L x)
    (∑' q : Γ ⧸ H, ((χ (q.out⁻¹ • z)) ^ 2 : ℝ) * J (q.out⁻¹ • z)) =
      c * ((χQ (OrbitSurface.projection Γ z)) ^ 2 : ℝ) +
        Complex.ofReal (actualCyclicScalarPeriodization H (fun x => χ x ^ 2 * F x) z) := by
  intro H L P K F J
  have hJ (x : ℍ) : ((J x).re : ℂ) = J x :=
    original_regularized_green_diagonal_ofReal L r w hr hw c x hCont
  have hLocalTerm (x : ℍ) :
      ((χ x)^2 : ℝ) * J x = Complex.ofReal ((χ x)^2 * (J x).re) := by
    rw [Complex.ofReal_mul,hJ]
  have hRead := original_embedded_cyclic_green_weighted_diagonal γ hPow r w hr hw
    c V hV χ χQ hOff hInv hLocal hOffQ z
  simp_rw [hLocalTerm,← Complex.ofReal_tsum]
  change Complex.ofReal (actualCyclicScalarPeriodization H (fun x => χ x^2 * (J x).re) z) = _
  rw [hRead,Complex.ofReal_add,Complex.ofReal_mul,
    original_free_green_relative_diagonal_ofReal r w hr hw c hCont]

end WP.V5.Spectral.SchulzeExact
