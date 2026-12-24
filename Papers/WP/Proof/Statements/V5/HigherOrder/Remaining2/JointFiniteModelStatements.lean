import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.JointFiniteModelDefinitions
import Papers.WP.Proof.HigherOrder.V5JointSourceComplete
import Papers.WP.Proof.Volumes.OriginFiniteModel
import Papers.WP.Proof.Volumes.MarkedGeneratingPositivity

/-! One finite model, with actual formula and ordinary analytic branch data.
Every comparison bound is a producer conclusion, not a field of the branch
specification. All ranges use the same L and the same J=floor(kappa*h). -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Remaining2
open WP WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining

/-- The same J=floor(kappa*h) marked model on real, central Fourier and origin
contours. Its source formula and ordinary traces precede all own comparison
conclusions. Constants precede genus, saddle, coefficient and eventual output
order; no eventual output order occurs in this model selection. Temporary
Task2 admission. -/
theorem one_joint_linear_order_finite_model (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
      (xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
      MarkedGevreyOneFamily P p Ω L Cfe Bfe ∧
      OrdinaryMarkedSourceGerms p Ω U S Bc Yc ∧
      0 < cFE ∧ 0 < κ ∧ κ ≤ cFE ∧ κ*Bfe < 1/2 ∧
      0 < rsrc ∧ OrdinaryOriginPhaseData p S Bc xν Qν Z R rsrc ∧
      Metric.closedBall (0 : ℂ) rsrc ⊆ U ∧
      (∀ z : ℂ, ‖z‖ ≤ rsrc → Yc z = PositiveConvolution.planarInverse P z) ∧
      (∀ u ν : ℂ, ‖u‖ < R → ‖ν‖ < R → ‖Z (u,ν)‖ < rsrc) ∧
      0 < ν0 ∧ ν0 < R ∧ 0 < νstar ∧ νstar < ν0 ∧ 0 < d ∧ 4*d ≤ rsrc ∧
      Metric.closedBall (0 : ℂ) (4*d) ⊆ U ∧
      0 < Camp ∧ 0 < Cpo ∧ 0 < Bpo ∧
      (∀ s, AnalyticOnNhd ℂ (originPoissonAmplitude P p s Bc L Z)
        (Metric.ball 0 R ×ˢ Metric.ball 0 R)) ∧
      (∀ s v, v ∈ Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R →
        ‖originPoissonAmplitude P p s Bc L Z v‖ ≤ Camp*Bfe^s*(s.factorial : ℝ)) ∧
      (∀ ν ∈ Icc (0 : ℝ) ν0, xν (ν : ℂ) = (XR (densityY (2*ν)) : ℂ)) ∧
      poissonLeadingAmplitude P p Bc L Z 0 = 1 ∧
      (∀ ν : ℂ, ‖ν‖ ≤ ν0 → 1/2 ≤ ‖poissonLeadingAmplitude P p Bc L Z ν‖) ∧
      (∀ j, AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude P p s Bc L Z) j) (Metric.ball 0 ν0)) ∧
      (∀ j ν, ‖ν‖ < ν0 → ‖normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude P p s Bc L Z) j ν‖ ≤ Cpo*Bpo^j*(j.factorial : ℝ)) ∧
      (∀ j, normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude P p s Bc L Z) j 0 = (markedCoefficient P p j 0 : ℂ)) ∧
      0 < η ∧ η ≤ νstar/2 ∧ 0 < τ ∧ 0 < a0 ∧ 0 < a ∧ a ≤ a0 ∧
      0 < c ∧ 0 < cPhase ∧ 1 ≤ C ∧ 1 < H ∧
      (∀ x ∈ Ioo (0 : ℝ) xCritical, Psi x < η → x < d/4) ∧
      (∀ x ∈ Ioo (0 : ℝ) xCritical, Psi x ≤ ν0 → (x : ℂ) ∈ Metric.ball 0 rsrc) ∧
      (∀ x ∈ Ioo (0 : ℝ) xCritical, Psi x ≤ νstar → ∀ θ : ℝ,
        (x : ℂ)*Complex.exp ((θ : ℂ)*Complex.I) ∈ U ∧
        (S ((x : ℂ)*Complex.exp ((θ : ℂ)*Complex.I))-S x).re ≤
          -cPhase*x*(1-Real.cos θ)) ∧
      (∀ g : ℕ, Stable g p → H ≤ (complexity g p : ℝ) →
        let h : ℝ := complexity g p
        let J := ⌊κ*h⌋₊
        Bfe*((J : ℝ)+1)/h < 1/2 ∧
        (∀ K : ℕ, (K : ℝ) ≤ cFE*h → ∀ Y ∈ Ico (0 : ℝ) y₀,
          |Real.pi*markedF P g p (XR Y)/markedModel g p Y-
            ∑ s ∈ Finset.range (K+1), markedCoefficient P p s Y/h^s| ≤
              Cfe*Bfe^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
        (∀ z ∈ Ω, ‖finiteMarkedFactor L h J z-1‖ ≤ C/h) ∧
        (∀ k : ℕ, (k : ℝ)/h ≤ ν0 →
          WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k =
            (markedModel g p 0/Real.pi : ℂ)*
              Complex.exp ((h : ℂ)*(S (xν ((k : ℝ)/h))-(k : ℝ)/h+
                ((k : ℝ)/h : ℂ)*Complex.log (Qν ((k : ℝ)/h))))*
              (h : ℂ)^k/(k.factorial : ℂ)*
              poissonFamilyOperator (fun s => originPoissonAmplitude P p s Bc L Z) J h k) ∧
        (∀ k K : ℕ, (k : ℝ)/h ≤ ν0 → K < J → (K : ℝ) ≤ h/2 →
          ‖poissonFamilyOperator (fun s => originPoissonAmplitude P p s Bc L Z) J h k/
              poissonLeadingAmplitude P p Bc L Z ((k : ℝ)/h)-
            ∑ j ∈ Finset.range (K+1), (h : ℂ)⁻¹^j*
              normalizedPoissonFamilyCoefficient (fun s => originPoissonAmplitude P p s Bc L Z)
                j ((k : ℝ)/h)‖ ≤ Cpo*Bpo^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
        AnalyticOnNhd ℂ (sourceFiniteModel g p L S Bc Yc κ) U ∧
        (∀ x ∈ Ico (0 : ℝ) xCritical,
          sourceFiniteModel g p L S Bc Yc κ x =
            (markedModel g p (inverseY x)/Real.pi*
              realFiniteMarkedFactor P p h J (inverseY x) : ℂ) ∧
          sourceMarkedFunction P g p x = (markedF P g p x : ℂ) ∧
          sourceFiniteModel g p L S Bc Yc κ x ≠ 0 ∧ sourceMarkedFunction P g p x ≠ 0 ∧
          ‖sourceModelRelativeError P g p L S Bc Yc κ x‖ ≤ C*Real.exp (-a0*h)) ∧
        (∀ z : ℂ, ‖z‖ ≤ 4*d →
          ‖(sourceMarkedFunction P g p z-sourceFiniteModel g p L S Bc Yc κ z)/
            (markedModel g p 0/Real.pi : ℂ)‖ ≤ C*Real.exp (C*h*d)) ∧
        (∀ x ∈ Icc (0 : ℝ) d,
          ‖(sourceMarkedFunction P g p x-sourceFiniteModel g p L S Bc Yc κ x)/
            (markedModel g p 0/Real.pi : ℂ)‖ ≤ C*Real.exp (-a0*h+C*h*d)) ∧
        (∀ z : ℂ, ‖z‖ ≤ d/4 →
          ‖(sourceMarkedFunction P g p z-sourceFiniteModel g p L S Bc Yc κ z)/
            (markedModel g p 0/Real.pi : ℂ)‖ ≤ C*Real.exp (-a*h)) ∧
        (∀ k : ℕ, (k : ℝ) < η*h →
          ‖WP.coeff (sourceMarkedFunction P g p) k-
            WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k‖ ≤
              C*extractionQ g p k*Real.exp (-a*h)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ioo (0 : ℝ) xCritical, (k : ℝ) = h*Psi x →
          let σ := Real.sqrt (h*euler Psi x)
          let m := min h (k : ℝ)
          let F := sourceCentered (sourceMarkedFunction P g p) x σ k
          let M := sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k
          AnalyticOnNhd ℂ F (Metric.ball 0 (c*Real.sqrt m)) ∧
          AnalyticOnNhd ℂ M (Metric.ball 0 (c*Real.sqrt m)) ∧
          (∀ w : ℂ, ‖w‖ ≤ c*Real.sqrt m →
            (x : ℂ)*Complex.exp (w/(σ : ℂ)) ∈ U ∧
            x*Real.exp (w.re/σ) ∈ Ioo (0 : ℝ) xCritical ∧
            ‖F w‖ ≤ C*Real.exp (C*‖w‖^2+C*‖w‖) ∧
            ‖M w‖ ≤ C*Real.exp (C*‖w‖^2+C*‖w‖)) ∧
          (∀ u : ℝ, |u| ≤ c*Real.sqrt m →
            F u = M u*(1+sourceModelRelativeError P g p L S Bc Yc κ (x*Real.exp (u/σ)))/
              (1+sourceModelRelativeError P g p L S Bc Yc κ x) ∧
            ‖F u-M u‖ ≤ C*Real.exp (-a0*h+C*u^2+C*|u|)) ∧
          ((η*h ≤ (k : ℝ)) →
            let T := τ*Real.sqrt h
            4*T ≤ c*Real.sqrt m ∧ T < Real.pi*σ ∧
            (∀ t ∈ Icc (-T) T,
              ‖F ((t : ℂ)*Complex.I)-M ((t : ℂ)*Complex.I)‖ ≤ C*Real.exp (-a*h)) ∧
            ‖∫ t : ℝ in -T..T, F ((t : ℂ)*Complex.I)-M ((t : ℂ)*Complex.I)‖ ≤
              C*Real.exp (-a*h) ∧
            (∫ t : ℝ in {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ},
              ‖F ((t : ℂ)*Complex.I)‖) ≤ C*Real.exp (-a*h) ∧
            (∫ t : ℝ in -T..T, ‖M ((t : ℂ)*Complex.I)‖) ≤ C ∧
            ‖WP.coeff (sourceMarkedFunction P g p) k-
              (x : ℂ)⁻¹^k/(2*(Real.pi : ℂ)*(σ : ℂ))*
                ∫ t : ℝ in -T..T,
                  Complex.exp (-Complex.I*(k : ℂ)*(t : ℂ)/(σ : ℂ))*
                    sourceFiniteModel g p L S Bc Yc κ ((x : ℂ)*Complex.exp (Complex.I*(t : ℂ)/(σ : ℂ)))‖ ≤
                      C*extractionQ g p k*Real.exp (-a*h)) ∧
          (Psi x ≤ νstar →
            (∀ t ∈ Icc (-(Real.pi*σ)) (Real.pi*σ),
              ‖M ((t : ℂ)*Complex.I)‖ ≤ C*Real.exp (-cPhase*t^2)) ∧
            WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k =
              (x : ℂ)⁻¹^k/(2*(Real.pi : ℂ))*
                ∫ θ : ℝ in -Real.pi..Real.pi,
                  Complex.exp (-Complex.I*(k : ℂ)*(θ : ℂ))*
                    sourceFiniteModel g p L S Bc Yc κ ((x : ℂ)*Complex.exp (Complex.I*(θ : ℂ))))) ∧
        (∀ k : ℕ, (k : ℝ)/h ≤ νstar →
          ‖WP.coeff (sourceMarkedFunction P g p) k-
            WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k‖ ≤
              C*extractionQ g p k*Real.exp (-a*h))) := by
  exact WP.HigherOrder.V5.one_joint_linear_order_finite_model_proved P p hp

end WP.V5.Task2.HigherOrder.Remaining2
