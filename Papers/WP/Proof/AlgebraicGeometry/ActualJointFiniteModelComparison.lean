import Papers.WP.Proof.HigherOrder.LocalComparisonSource
import Papers.WP.Proof.Statements.V5.HigherOrder.IntermediateStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining2.JointFiniteModelStatements
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! The two comparison estimates on the common realized intersection theory. -/

open Set Filter MeasureTheory Asymptotics
open scoped _root_.Topology
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.HigherOrder

open Set

theorem joint_local_comparison_marked_source :
    ∀ (p:ℕ) (_hp:1≤p),
    ∃(Ω:Set ℂ)(L:ℕ→ℂ→ℂ)(C B c H:ℝ),
      IsOpen Ω ∧ (∀Y∈Icc (0:ℝ) y₀,(Y:ℂ)∈Ω) ∧
      0<C ∧ 0<B ∧ 0<c ∧ 0<H ∧
      (∀j,AnalyticOnNhd ℂ (L j) Ω) ∧
      (∀z,L 0 z=1) ∧
      (∀j Y,Y∈Icc (0:ℝ) y₀→L j Y=(markedCoefficient jointTheory p j Y:ℂ)) ∧
      (∀j z,z∈Ω→‖L j z‖≤C*B^j*(j.factorial:ℝ)^2) ∧
      ∀g K:ℕ,H≤(complexity g p:ℝ)→
        (K:ℝ)≤c*Real.sqrt (complexity g p:ℝ)→
        2*B*((K:ℝ)+1)^2≤(complexity g p:ℝ)→
        let h:ℝ:=complexity g p
        (∀z∈Ω,‖finiteMarkedFactor L h K z-1‖≤2*C*B/h ∧
          1/2≤‖finiteMarkedFactor L h K z‖ ∧
          ‖finiteMarkedFactor L h K z‖≤2 ∧ finiteMarkedFactor L h K z≠0) ∧
        (∀Y∈Icc (0:ℝ) y₀,
          finiteMarkedFactor L h K (Y:ℂ)=(realFiniteMarkedFactor jointTheory p h K Y:ℂ)) ∧
        (∀Y∈Ico (0:ℝ) y₀,
          |(Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y)/
            realFiniteMarkedFactor jointTheory p h K Y-1|≤
              2*C*B^(K+1)*((K+1).factorial:ℝ)^2/h^(K+1)) :=
  local_comparison_marked_source jointTheory

end WP.HigherOrder

namespace WP.V5.Task2.HigherOrder

open Set Filter Asymptotics
open scoped _root_.Topology BigOperators
open WP WP.HigherOrder

theorem joint_finite_model_pointwise_comparison :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ D : ℝ, 0 < D ∧ ∀ (K : ℕ) (A₀ : ℝ), 0 < A₀ →
      ∃ C H C₀ : ℝ, 0 < C ∧ 1 < H ∧ 0 < C₀ ∧
      ∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
      ∀ x ∈ Ioo (0:ℝ) xCritical,
        let h : ℝ := complexity g p
        let M := min h (k:ℝ)
        let T := Real.sqrt (A₀*Real.log h)
        let σ := Real.sqrt (h*euler Psi x)
        (k:ℝ) = h*Psi x → C₀*Real.log h ≤ M →
          ∃ F : ℂ → ℂ, IsLocalFiniteMarkedModel jointTheory g p k K x (16*T) F ∧
            ∀ t : ℝ, |t| ≤ T →
              ‖WP.realCenteredMarkedGenerating jointTheory g p x k σ ((t:ℂ)*Complex.I)-
                F ((t:ℂ)*Complex.I)‖ ≤ C*Real.rpow h (-((K:ℝ)+1)/2+D*A₀) :=
  finite_model_pointwise_comparison jointTheory

end WP.V5.Task2.HigherOrder

namespace WP.V5.Task2.HigherOrder.Remaining2

open Set Filter MeasureTheory
open scoped _root_.Topology BigOperators
open WP WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining

theorem joint_one_joint_linear_order_finite_model :
    ∀ (p : ℕ) (_hp : 1 ≤ p),
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
      (xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
      MarkedGevreyOneFamily jointTheory p Ω L Cfe Bfe ∧
      OrdinaryMarkedSourceGerms p Ω U S Bc Yc ∧
      0 < cFE ∧ 0 < κ ∧ κ ≤ cFE ∧ κ*Bfe < 1/2 ∧
      0 < rsrc ∧ OrdinaryOriginPhaseData p S Bc xν Qν Z R rsrc ∧
      Metric.closedBall (0 : ℂ) rsrc ⊆ U ∧
      (∀ z : ℂ, ‖z‖ ≤ rsrc → Yc z = PositiveConvolution.planarInverse jointTheory z) ∧
      (∀ u ν : ℂ, ‖u‖ < R → ‖ν‖ < R → ‖Z (u,ν)‖ < rsrc) ∧
      0 < ν0 ∧ ν0 < R ∧ 0 < νstar ∧ νstar < ν0 ∧ 0 < d ∧ 4*d ≤ rsrc ∧
      Metric.closedBall (0 : ℂ) (4*d) ⊆ U ∧
      0 < Camp ∧ 0 < Cpo ∧ 0 < Bpo ∧
      (∀ s, AnalyticOnNhd ℂ (originPoissonAmplitude jointTheory p s Bc L Z)
        (Metric.ball 0 R ×ˢ Metric.ball 0 R)) ∧
      (∀ s v, v ∈ Metric.ball (0 : ℂ) R ×ˢ Metric.ball (0 : ℂ) R →
        ‖originPoissonAmplitude jointTheory p s Bc L Z v‖ ≤ Camp*Bfe^s*(s.factorial : ℝ)) ∧
      (∀ ν ∈ Icc (0 : ℝ) ν0, xν (ν : ℂ) = (XR (densityY (2*ν)) : ℂ)) ∧
      poissonLeadingAmplitude jointTheory p Bc L Z 0 = 1 ∧
      (∀ ν : ℂ, ‖ν‖ ≤ ν0 → 1/2 ≤ ‖poissonLeadingAmplitude jointTheory p Bc L Z ν‖) ∧
      (∀ j, AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude jointTheory p s Bc L Z) j) (Metric.ball 0 ν0)) ∧
      (∀ j ν, ‖ν‖ < ν0 → ‖normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude jointTheory p s Bc L Z) j ν‖ ≤ Cpo*Bpo^j*(j.factorial :
          ℝ)) ∧
      (∀ j, normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude jointTheory p s Bc L Z) j 0 = (markedCoefficient
          jointTheory p j 0 : ℂ)) ∧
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
          |Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y-
            ∑ s ∈ Finset.range (K+1), markedCoefficient jointTheory p s Y/h^s| ≤
              Cfe*Bfe^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
        (∀ z ∈ Ω, ‖finiteMarkedFactor L h J z-1‖ ≤ C/h) ∧
        (∀ k : ℕ, (k : ℝ)/h ≤ ν0 →
          WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k =
            (markedModel g p 0/Real.pi : ℂ)*
              Complex.exp ((h : ℂ)*(S (xν ((k : ℝ)/h))-(k : ℝ)/h+
                ((k : ℝ)/h : ℂ)*Complex.log (Qν ((k : ℝ)/h))))*
              (h : ℂ)^k/(k.factorial : ℂ)*
              poissonFamilyOperator (fun s => originPoissonAmplitude jointTheory p s Bc L Z) J h
                k) ∧
        (∀ k K : ℕ, (k : ℝ)/h ≤ ν0 → K < J → (K : ℝ) ≤ h/2 →
          ‖poissonFamilyOperator (fun s => originPoissonAmplitude jointTheory p s Bc L Z) J h k/
              poissonLeadingAmplitude jointTheory p Bc L Z ((k : ℝ)/h)-
            ∑ j ∈ Finset.range (K+1), (h : ℂ)⁻¹^j*
              normalizedPoissonFamilyCoefficient (fun s => originPoissonAmplitude jointTheory p
                s Bc L Z)
                j ((k : ℝ)/h)‖ ≤ Cpo*Bpo^(K+1)*((K+1).factorial : ℝ)/h^(K+1)) ∧
        AnalyticOnNhd ℂ (sourceFiniteModel g p L S Bc Yc κ) U ∧
        (∀ x ∈ Ico (0 : ℝ) xCritical,
          sourceFiniteModel g p L S Bc Yc κ x =
            (markedModel g p (inverseY x)/Real.pi*
              realFiniteMarkedFactor jointTheory p h J (inverseY x) : ℂ) ∧
          sourceMarkedFunction jointTheory g p x = (markedF jointTheory g p x : ℂ) ∧
          sourceFiniteModel g p L S Bc Yc κ x ≠ 0 ∧ sourceMarkedFunction jointTheory g p x ≠ 0 ∧
          ‖sourceModelRelativeError jointTheory g p L S Bc Yc κ x‖ ≤ C*Real.exp (-a0*h)) ∧
        (∀ z : ℂ, ‖z‖ ≤ 4*d →
          ‖(sourceMarkedFunction jointTheory g p z-sourceFiniteModel g p L S Bc Yc κ z)/
            (markedModel g p 0/Real.pi : ℂ)‖ ≤ C*Real.exp (C*h*d)) ∧
        (∀ x ∈ Icc (0 : ℝ) d,
          ‖(sourceMarkedFunction jointTheory g p x-sourceFiniteModel g p L S Bc Yc κ x)/
            (markedModel g p 0/Real.pi : ℂ)‖ ≤ C*Real.exp (-a0*h+C*h*d)) ∧
        (∀ z : ℂ, ‖z‖ ≤ d/4 →
          ‖(sourceMarkedFunction jointTheory g p z-sourceFiniteModel g p L S Bc Yc κ z)/
            (markedModel g p 0/Real.pi : ℂ)‖ ≤ C*Real.exp (-a*h)) ∧
        (∀ k : ℕ, (k : ℝ) < η*h →
          ‖WP.coeff (sourceMarkedFunction jointTheory g p) k-
            WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k‖ ≤
              C*extractionQ g p k*Real.exp (-a*h)) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ioo (0 : ℝ) xCritical, (k : ℝ) = h*Psi x →
          let σ := Real.sqrt (h*euler Psi x)
          let m := min h (k : ℝ)
          let F := sourceCentered (sourceMarkedFunction jointTheory g p) x σ k
          let M := sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k
          AnalyticOnNhd ℂ F (Metric.ball 0 (c*Real.sqrt m)) ∧
          AnalyticOnNhd ℂ M (Metric.ball 0 (c*Real.sqrt m)) ∧
          (∀ w : ℂ, ‖w‖ ≤ c*Real.sqrt m →
            (x : ℂ)*Complex.exp (w/(σ : ℂ)) ∈ U ∧
            x*Real.exp (w.re/σ) ∈ Ioo (0 : ℝ) xCritical ∧
            ‖F w‖ ≤ C*Real.exp (C*‖w‖^2+C*‖w‖) ∧
            ‖M w‖ ≤ C*Real.exp (C*‖w‖^2+C*‖w‖)) ∧
          (∀ u : ℝ, |u| ≤ c*Real.sqrt m →
            F u = M u*(1+sourceModelRelativeError jointTheory g p L S Bc Yc κ (x*Real.exp (u/σ)))/
              (1+sourceModelRelativeError jointTheory g p L S Bc Yc κ x) ∧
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
            ‖WP.coeff (sourceMarkedFunction jointTheory g p) k-
              (x : ℂ)⁻¹^k/(2*(Real.pi : ℂ)*(σ : ℂ))*
                ∫ t : ℝ in -T..T,
                  Complex.exp (-Complex.I*(k : ℂ)*(t : ℂ)/(σ : ℂ))*
                    sourceFiniteModel g p L S Bc Yc κ ((x : ℂ)*Complex.exp (Complex.I*(t : ℂ)/(σ
                      : ℂ)))‖ ≤
                      C*extractionQ g p k*Real.exp (-a*h)) ∧
          (Psi x ≤ νstar →
            (∀ t ∈ Icc (-(Real.pi*σ)) (Real.pi*σ),
              ‖M ((t : ℂ)*Complex.I)‖ ≤ C*Real.exp (-cPhase*t^2)) ∧
            WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k =
              (x : ℂ)⁻¹^k/(2*(Real.pi : ℂ))*
                ∫ θ : ℝ in -Real.pi..Real.pi,
                  Complex.exp (-Complex.I*(k : ℂ)*(θ : ℂ))*
                    sourceFiniteModel g p L S Bc Yc κ ((x : ℂ)*Complex.exp (Complex.I*(θ :
                      ℂ))))) ∧
        (∀ k : ℕ, (k : ℝ)/h ≤ νstar →
          ‖WP.coeff (sourceMarkedFunction jointTheory g p) k-
            WP.coeff (sourceFiniteModel g p L S Bc Yc κ) k‖ ≤
              C*extractionQ g p k*Real.exp (-a*h))) :=
  one_joint_linear_order_finite_model jointTheory

end WP.V5.Task2.HigherOrder.Remaining2
