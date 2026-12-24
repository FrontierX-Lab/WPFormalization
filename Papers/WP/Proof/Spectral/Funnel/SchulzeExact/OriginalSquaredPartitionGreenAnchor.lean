import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRelativeGreenInitialAnchor

/-! The real initial trace of a single squared partition, after exact
complete cyclic end subtraction and the original small spectral poles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory WP.Geometry.HyperbolicModel
open scoped BigOperators UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

local instance (a : ℝ≥0) : DiscreteTopology (sourceGroup a) :=
  literalNormalSourceFamily.discrete a
local instance (a : ℝ≥0) : IsCancelSMul (sourceGroup a) ℍ :=
  literalNormalSourceFamily.free a

set_option maxHeartbeats 800000 in
-- Elaborating the measured quotient identities under the finite end sum needs this bound.
/-- The complete end contributions and the single physical cutouts are
paired before integration. After subtracting the true identity and small
spectral corrections, the initial real trace has the exact original
relative logarithmic derivative. -/
theorem original_real_squared_partition_green_anchor
    (F : NormalSourceFamily) (a : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    {ι : Type*} [Fintype ι]
    (core : OrbitSurface (sourceGroup a) → ℝ) (endWt : ι → OrbitSurface (sourceGroup a) → ℝ)
    (hCore : Continuous core) (hCompact : HasCompactSupport core)
    (hPartition : ∀ p, core p ^ 2 + ∑ j, (endWt j p) ^ 2 = 1)
    (model cutout : ι → ℍ → ℝ) (short : ℍ → ℝ) (complementIntegral : ι → ℝ)
    (hModel : ∀ z, (∑ i, model i z) =
      (originalParabolicGreenDiagonal (sourceGroup a) r z -
        originalParabolicGreenDiagonal (sourceGroup a) w z) + short z)
    (hShort : IntegrableOn short (OrbitSurface.fundamentalDomain (sourceGroup a)))
    (hShortValue :
      Complex.ofReal (∫ z in OrbitSurface.fundamentalDomain (sourceGroup a), short z) =
        logDeriv (sourceEdgeFactor a) (r : ℂ) / (2 * (r : ℂ) - 1) -
          logDeriv (sourceEdgeFactor a) (w : ℂ) / (2 * (w : ℂ) - 1))
    (hEnd : ∀ i, IntegrableOn (fun z => model i z - cutout i z)
      (OrbitSurface.fundamentalDomain (sourceGroup a)))
    (hEndValue : ∀ i, (∫ z in OrbitSurface.fundamentalDomain (sourceGroup a),
      model i z - cutout i z) = complementIntegral i) :
    let Γ := sourceGroup a
    let D := OrbitSurface.fundamentalDomain Γ
    let P := Function.update (fun u : ℝ =>
      freeHyperbolicGreenProfile (r : ℂ) u - freeHyperbolicGreenProfile (w : ℂ) u) 0 c
    let T (z : ℍ) := (orbitRegularizedGreenDifferenceKernel Γ P
      (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ z)).re -
        c.re * (∑ i, (endWt i (OrbitSurface.projection Γ z))^2) - ∑ i, cutout i z
    let d (v : ℝ) : ℂ := 2*(v : ℂ)-1
    let L (v : ℝ) := logDeriv (fullSmallSpectralPolynomial F a) (v : ℂ) / d v
    IntegrableOn T D ∧
      Complex.ofReal (∫ z in D, T z) - Complex.ofReal (∑ i, complementIntegral i) -
        Complex.ofReal (c.re * (∫ z in D, (core (OrbitSurface.projection Γ z))^2)) -
          (L r - L w) =
        actualInitialGreenRegularLogTrace F a r / d r -
          actualInitialGreenRegularLogTrace F a w / d w := by
  intro Γ D P T d L
  classical
  let μ := (volume : Measure ℍ).restrict D
  let C (z : ℍ) := (core (OrbitSurface.projection Γ z))^2
  let A (z : ℍ) := c.re * C z
  let X := originalHyperbolicGreenDiagonal Γ r
  let Y := originalHyperbolicGreenDiagonal Γ w
  let E (i : ι) (z : ℍ) := model i z - cutout i z
  let M (z : ℍ) := A z + X z - Y z - short z
  have hP : MeasurePreserving (OrbitSurface.projection Γ) μ (OrbitSurface.area Γ) :=
    ⟨OrbitSurface.measurable_projection Γ,
      (OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)).symm⟩
  have hComp : HasCompactSupport (fun p => core p^2) := by
    rw [show (fun p => core p^2) = core * core from funext (fun p => pow_two (core p))]
    exact hCompact.mul_right
  have hC : Integrable C μ :=
    hP.integrable_comp_of_integrable ((hCore.pow 2).integrable_of_hasCompactSupport hComp)
  have hA : Integrable A μ := hC.const_mul c.re
  obtain ⟨hX,hXVal⟩ := original_hyperbolic_green_diagonal_integral a r hr
  obtain ⟨hY,hYVal⟩ := original_hyperbolic_green_diagonal_integral a w hw
  have hM : Integrable M μ := ((hA.add hX).sub hY).sub hShort
  have hEs : Integrable (fun z => ∑ i, E i z) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hEnd i)
  have hPoint (z : ℍ) : T z = M z + ∑ i, E i z := by
    dsimp only [T,M,A,E]
    rw [original_relative_green_geometric_diagonal Γ r w hr hw z c, Finset.sum_sub_distrib,
      hModel]
    have hWeight := congrArg (fun x : ℝ => c.re * x) (hPartition (OrbitSurface.projection Γ z))
    rw [mul_add,mul_one] at hWeight
    dsimp only [C,X,Y]
    linarith only [hWeight]
  have hEVal : (∫ z, ∑ i, E i z ∂μ) = ∑ i, complementIntegral i := by
    rw [integral_finsetSum _ (fun i _ => hEnd i)]
    exact Finset.sum_congr rfl (fun i _ => hEndValue i)
  have hMVal : (∫ z,M z ∂μ) = c.re * (∫ z,C z ∂μ) +
      (actualHyperbolicGreenMass a r).toReal - (actualHyperbolicGreenMass a w).toReal -
        (∫ z,short z ∂μ) := by
    have hAX : Integrable (fun z => A z + X z) μ := hA.add hX
    have hAXY : Integrable (fun z => A z + X z - Y z) μ := hAX.sub hY
    calc
      _ = (∫ z, A z + X z - Y z ∂μ) - ∫ z, short z ∂μ := integral_sub hAXY hShort
      _ = ((∫ z, A z + X z ∂μ) - ∫ z, Y z ∂μ) - ∫ z, short z ∂μ :=
        congrArg (fun u => u - ∫ z, short z ∂μ) (integral_sub hAX hY)
      _ = _ := by
        have hXv : (∫ z, X z ∂μ) = (actualHyperbolicGreenMass a r).toReal := hXVal
        have hYv : (∫ z, Y z ∂μ) = (actualHyperbolicGreenMass a w).toReal := hYVal
        rw [integral_add hA hX,hXv,hYv]
        unfold A
        rw [integral_const_mul]
  have hT : T = fun z => M z + ∑ i, E i z := funext hPoint
  have hTVal : (∫ z,T z ∂μ) = c.re * (∫ z,C z ∂μ) +
      (actualHyperbolicGreenMass a r).toReal - (actualHyperbolicGreenMass a w).toReal -
        (∫ z,short z ∂μ) + ∑ i, complementIntegral i := by
    rw [hT,integral_add hM hEs,hMVal,hEVal]
  have hTi : IntegrableOn T D := by
    rw [hT]
    exact hM.add hEs
  refine ⟨hTi,?_⟩
  have hDen (v : ℝ) (hv : 1 < v) : d v ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [d,Complex.mul_re,Complex.sub_re] at h
    linarith
  let S (v : ℝ) := logDeriv (sourceEdgeFactor a) (v : ℂ) / d v
  have hRead (v : ℝ) (hv : 1 < v) :
      actualInitialGreenRegularLogTrace F a v / d v =
        ((actualHyperbolicGreenMass a v).toReal : ℂ) - S v - L v := by
    unfold actualInitialGreenRegularLogTrace S L
    push_cast
    change (d v * ((actualHyperbolicGreenMass a v).toReal : ℂ) -
      logDeriv (sourceEdgeFactor a) (v : ℂ) -
        logDeriv (fullSmallSpectralPolynomial F a) (v : ℂ)) / d v = _
    rw [sub_div,sub_div,mul_div_cancel_left₀ _ (hDen v hv)]
  change Complex.ofReal (∫ z,T z ∂μ) - Complex.ofReal (∑ i,complementIntegral i) -
    Complex.ofReal (c.re * ∫ z,C z ∂μ) - (L r - L w) = _
  rw [hTVal,hRead r hr,hRead w hw]
  push_cast
  have hShortValue' : Complex.ofReal (∫ z,short z ∂μ) = S r - S w := hShortValue
  rw [hShortValue']
  ring

end WP.V5.Spectral.SchulzeExact
