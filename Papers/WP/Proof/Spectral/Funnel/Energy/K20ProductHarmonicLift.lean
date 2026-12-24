import Papers.WP.Proof.Spectral.Funnel.Energy.K20K22NormalizedObservation

/-! The actual harmonic lift on the product used in the proof of (K.20). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace WP.V5.Spectral.FunnelModes

open Set WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original normalized state is pulled back to the half-plane before
the additional Euclidean factor is introduced. -/
def actualEigenfunctionProductLift (β : ℝ) (u : ActualPDE.Surface Γ → ℂ) :
    ℂ × ℝ → ℝ :=
  fun p => Real.exp (Real.sqrt β * p.2) * (ActualPDE.zeroExtendedLift Γ u p.1).re

/-- The positive state has a positive smooth harmonic lift. In half-plane
coordinates the analytic-sign product operator is
`y² (∂ₓ² + ∂ᵧ²) + ∂ₜ²`. -/
theorem actual_eigenfunction_product_lift_harmonic (β : ℝ) (hβ : 0 ≤ β)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
    (hPos : ∀ x, 0 < (u x).re) :
    let U := actualEigenfunctionProductLift Γ β u
    ContDiffOn ℝ (⊤ : ℕ∞) U (ActualPDE.upperHalfPlaneSet ×ˢ univ) ∧
      (∀ (z : ℍ) (t : ℝ), 0 < U ((z : ℂ),t)) ∧
      ∀ (z : ℍ) (t : ℝ),
        z.im ^ 2 * Laplacian.laplacian (fun w => U (w,t)) (z : ℂ) +
          Laplacian.laplacian (fun τ => U ((z : ℂ),τ)) t = 0 := by
  let f : ℂ → ℝ := Complex.reCLM ∘ ActualPDE.zeroExtendedLift Γ u
  let a := Real.sqrt β
  have ha : a*a = β := by
    rw [← sq]
    exact Real.sq_sqrt hβ
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f ActualPDE.upperHalfPlaneSet :=
    Complex.reCLM.contDiff.comp_contDiffOn hu.1.1
  have hRead (z : ℍ) : f (z : ℂ) = (u (OrbitSurface.projection Γ z)).re := by
    simp [f,ActualPDE.zeroExtendedLift,z.im_pos]
  have hExp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ => Real.exp (a*p.2)) := by fun_prop
  refine ⟨hExp.contDiffOn.mul (hf.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)), ?_, ?_⟩
  · intro z t
    change 0 < Real.exp (a*t)*f (z : ℂ)
    rw [hRead]
    exact mul_pos (Real.exp_pos _) (hPos _)
  · intro z t
    have hz : (z : ℂ) ∈ ActualPDE.upperHalfPlaneSet := z.im_pos
    have hOpen : IsOpen ActualPDE.upperHalfPlaneSet := UpperHalfPlane.isOpen_upperHalfPlaneSet
    have huC : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) :=
      (hu.1.1.contDiffAt (hOpen.mem_nhds hz)).of_le (by simp)
    have hfC : ContDiffAt ℝ 2 f (z : ℂ) := (hf.contDiffAt (hOpen.mem_nhds hz)).of_le (by simp)
    have hEq : z.im^2 * Laplacian.laplacian f (z : ℂ) + β*f (z : ℂ) = 0 := by
      have h := congrArg Complex.re (hu.2 z)
      unfold ActualPDE.positiveHyperbolicExpression at h
      simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
        Complex.ofReal_im,neg_zero,zero_mul,sub_zero] at h
      rw [show f = Complex.reCLM ∘ ActualPDE.zeroExtendedLift Γ u from rfl,
        huC.laplacian_CLM_comp_left]
      change z.im^2 * (Laplacian.laplacian (ActualPDE.zeroExtendedLift Γ u) (z : ℂ)).re +
        β*f (z : ℂ) = 0
      rw [hRead]
      linarith only [h]
    have hHorizontal : Laplacian.laplacian (fun w => Real.exp (a*t)*f w) (z : ℂ) =
        Real.exp (a*t) * Laplacian.laplacian f (z : ℂ) :=
      InnerProductSpace.laplacian_smul (Real.exp (a*t)) hfC
    have hD (q : ℝ) : HasDerivAt (fun τ => Real.exp (a*τ)*f (z : ℂ))
        (a*(Real.exp (a*q)*f (z : ℂ))) q := by
      convert ((((hasDerivAt_id q).const_mul a).exp).mul_const (f (z : ℂ))) using 1
      · rfl
      · simp only [id_eq,mul_one]
        ring
    have hVertical : Laplacian.laplacian (fun τ => Real.exp (a*τ)*f (z : ℂ)) t =
        β*(Real.exp (a*t)*f (z : ℂ)) := by
      rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real]
      simp only [show (2:ℕ) = (0+1)+1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
      rw [show deriv (fun τ => Real.exp (a*τ)*f (z : ℂ)) =
        (fun q => a*(Real.exp (a*q)*f (z : ℂ))) from funext fun q => (hD q).deriv,
        ((hD t).const_mul a).deriv, ← mul_assoc, ha]
    change z.im ^ 2 * Laplacian.laplacian (fun w => Real.exp (a*t)*f w) (z : ℂ) +
      Laplacian.laplacian (fun τ => Real.exp (a*τ)*f (z : ℂ)) t = 0
    rw [hHorizontal,hVertical]
    linear_combination Real.exp (a*t) * hEq

/-- The classical positive harmonic Harnack comparison on the complete
product `H² × ℝ`, restricted to one horizontal slice. In dimension three
the global log-gradient bound by two follows from Munteanu, arXiv:1106.3560,
introduction and Theorem 1, by taking the radius to infinity. -/
def PositiveProductHarmonicSliceHarnack : Prop :=
  ∀ U : ℂ × ℝ → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) U (ActualPDE.upperHalfPlaneSet ×ˢ univ) →
    (∀ (z : ℍ) (t : ℝ), 0 < U ((z : ℂ),t)) →
    (∀ (z : ℍ) (t : ℝ),
      z.im ^ 2 * Laplacian.laplacian (fun w => U (w,t)) (z : ℂ) +
        Laplacian.laplacian (fun τ => U ((z : ℂ),τ)) t = 0) →
    ∀ z q : ℍ, U ((z : ℂ),0) ≤ Real.exp (2*dist z q)*U ((q : ℂ),0)

/-- The input used in (K.20) follows from the general classical comparison
on the same product via the actual original eigenfunction lift. -/
theorem positive_hyperbolic_eigenfunction_harnack_of_product
    (hCY : PositiveProductHarmonicSliceHarnack) : PositiveHyperbolicEigenfunctionHarnack := by
  intro Γ _ _ β hβ _ u hu hPos z q
  obtain ⟨hSmooth,hP,hEq⟩ :=
    actual_eigenfunction_product_lift_harmonic Γ β hβ u hu (fun x => (hPos x).2)
  have h := hCY (actualEigenfunctionProductLift Γ β u) hSmooth hP hEq z q
  simpa [actualEigenfunctionProductLift,ActualPDE.zeroExtendedLift,z.im_pos,q.im_pos] using h

universe u v w

open MeasureTheory WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.CuspFourier WP.V5.Stage1.CuspObservation
open WP.V5.Task2.CriticalMoving.Next
open scoped ENNReal

variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- The original K.20 scalar product for the actual unit cusp observation
uses the general product Harnack estimate through the proved harmonic lift. -/
theorem actual_model_cusp_observation_L2_K20_of_product
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (hCY : PositiveProductHarmonicSliceHarnack) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ (s : Waist), 3 ≤ 2*Real.cosh (s.val/4) →
      let Γ := actualFunnelGroup s
      let := F.discrete s
      let := F.free s
      let β := actualFunnelEnergy F s
      let k := Real.sqrt (1/4-β)
      let w := 2*Real.cosh (s.val/4)
      let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4*Real.exp 1)
      ∃ (u : ActualPDE.Surface Γ→ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
        (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A≠⊤),
        let h := normalizedObservationL2 Γ A hA hfin
        ‖hu.1.2.toLp u‖=1 ∧
        hu.1.2.toLp u∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
        (∀ p, (u p).im=0 ∧ 0 < (u p).re) ∧ ‖h‖=1 ∧
          C₀*Real.sqrt (k/(1+s.val))*w^(-C) ≤ (inner ℂ (hu.1.2.toLp u) h).re :=
  actual_model_cusp_observation_L2_K20 D M N F hs
    (positive_hyperbolic_eigenfunction_harnack_of_product hCY)

end WP.V5.Spectral.FunnelModes
