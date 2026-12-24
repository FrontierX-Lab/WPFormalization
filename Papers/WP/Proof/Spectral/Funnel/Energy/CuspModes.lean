import Papers.WP.Proof.Spectral.Funnel.Energy.FermiLaplacian
import Papers.WP.Proof.Spectral.Funnel.Energy.HalfLineComparison
import Papers.WP.Proof.Geometry.ParabolicCylinderCoordinates

/-! The Fourier equation on the physical cusp of the actual eigensection. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Pull back the actual eigensection using its physical period-one cusp
frame and logarithmic height above the horocycle of length 1/Y. -/
def actualLogCuspPullback (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (p : ℝ × ℝ) : ℂ :=
  u (OrbitSurface.projection Γ (P • logarithmicCuspPoint Y hY p))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The signed parabolic deck generator gives exact angular periodicity. -/
theorem actual_log_cusp_periodic (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (γ : Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (r t : ℝ) :
    actualLogCuspPullback Γ u P Y hY (r,t+1) = actualLogCuspPullback Γ u P Y hY (r,t) := by
  have hPoint : logarithmicCuspPoint Y hY (r,t+1) = (1:ℝ) +ᵥ logarithmicCuspPoint Y hY (r,t) := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change t+1 = 1+t
      ring
    · change (logarithmicCuspPoint Y hY (r,t+1)).im =
        ((1:ℝ) +ᵥ logarithmicCuspPoint Y hY (r,t)).im
      rw [UpperHalfPlane.vadd_im]
      rfl
  have hConj : P * inFrame P γ = (γ : SL(2,ℝ)) * P := by unfold inFrame; group
  unfold actualLogCuspPullback
  rw [hPoint,←signed_unipotent_action _ _ hFrame,←mul_smul,hConj,mul_smul]
  exact congrArg u (OrbitSurface.projection_smul Γ γ (P • logarithmicCuspPoint Y hY (r,t)))

/-- The original native pointwise eigenfunction conditions at the differentiability
order needed for the cusp equations. -/
def IsC2EigenSection (β : ℝ) (u : ActualPDE.Surface Γ → ℂ) : Prop :=
  (ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet ∧
    MemLp u 2 (ActualPDE.surfaceArea Γ)) ∧
  ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
    (β : ℂ) * u (OrbitSurface.projection Γ z)

theorem isC2EigenSection_of_smooth {β : ℝ} {u : ActualPDE.Surface Γ → ℂ}
    (hu : ActualPDE.IsEigenSection Γ β u) : IsC2EigenSection Γ β u :=
  ⟨⟨hu.1.1.of_le (by simp), hu.1.2⟩, hu.2⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Smoothness and the exact cusp Laplacian are transported on the same
source at each height where the original equation is homogeneous. -/
theorem actual_log_cusp_complex_eigen_equation_on {m : WithTop ℕ∞} (hm : 2 ≤ m)
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (β : ℂ)
    (hSmooth : ContDiffOn ℝ m (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (S : Set ℝ)
    (hPDE : ∀ r ∈ S, ∀ t : ℝ,
      let z := P • logarithmicCuspPoint Y hY (r,t)
      ActualPDE.positiveHyperbolicExpression Γ u z = β * u (OrbitSurface.projection Γ z)) :
    let v := actualLogCuspPullback Γ u P Y hY
    ContDiff ℝ m v ∧ ∀ r ∈ S, ∀ t : ℝ,
      radialPartial (radialPartial v) (r,t)-radialPartial v (r,t) +
        (Y*Real.exp r)^2 • angularPartial (angularPartial v) (r,t) = (-β) • v (r,t) := by
  dsimp only
  let A := Matrix.SpecialLinearGroup.mapGL ℝ P
  let F := ActualPDE.zeroExtendedLift Γ u
  let G := F ∘ moebiusComplex A
  have hA : 0 < A.val.det := by simp [A]
  have hMob : ContDiffOn ℝ m (moebiusComplex A) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have h : ContDiffAt ℂ m (moebiusComplex A) z :=
      (UpperHalfPlane.analyticAt_smul hA (⟨z,hz⟩:ℍ)).contDiffAt
    exact (h.restrict_scalars ℝ).contDiffWithinAt
  have hF : ContDiffOn ℝ m F UpperHalfPlane.upperHalfPlaneSet := hSmooth
  have hG : ContDiffOn ℝ m G UpperHalfPlane.upperHalfPlaneSet :=
    hF.comp hMob (fun z _ => (A • UpperHalfPlane.ofComplex z).im_pos)
  have hV : (fun p : ℝ × ℝ => G (logarithmicCuspPoint Y hY p : ℂ)) =
      actualLogCuspPullback Γ u P Y hY := by
    funext p
    change F (moebiusComplex A (logarithmicCuspPoint Y hY p:ℂ)) = _
    simp only [moebiusComplex,UpperHalfPlane.ofComplex_apply]
    exact actual_complex_lift_projection Γ u (P • logarithmicCuspPoint Y hY p)
  constructor
  · rw [←hV,←contDiffOn_univ]
    have hZ : ContDiff ℝ m (fun p : ℝ × ℝ => (logarithmicCuspPoint Y hY p:ℂ)) :=
      Complex.equivRealProdCLM.symm.contDiff.comp
        (contDiff_snd.prodMk (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)))
    exact hG.comp hZ.contDiffOn (fun p _ => (logarithmicCuspPoint Y hY p).im_pos)
  intro r hr t
  let z := logarithmicCuspPoint Y hY (r,t)
  have h := physical_cusp_laplacian_c2 Y hY G (hG.of_le hm) r t
  dsimp only at h
  rw [hV] at h
  rw [show (Y*Real.exp r)^2=z.im^2 from rfl]
  change _ = (-β) • actualLogCuspPullback Γ u P Y hY (r,t)
  change _ = z.im^2 • Laplacian.laplacian G (z:ℂ) at h
  rw [h]
  have hz : ((A • z:ℍ):ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := (A • z).im_pos
  have hFs : ContDiffAt ℝ 2 F ((A • z:ℍ):ℂ) :=
    ((hF _ hz).contDiffAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)).of_le hm
  rw [hyperbolic_laplacian_moebius A hA F z hFs]
  have he := congrArg Neg.neg (hPDE r hr t)
  change (P • z).im^2 • Laplacian.laplacian (ActualPDE.zeroExtendedLift Γ u) ((P • z:ℍ):ℂ) =
    (-β) • u (OrbitSurface.projection Γ (P • z))
  simpa only [ActualPDE.positiveHyperbolicExpression,Complex.real_smul,Complex.ofReal_neg,smul_eq_mul,neg_mul,neg_neg]
    using he

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Smoothness and the exact cusp Laplacian are transported on the same
source by Möbius invariance of the proved differential expression. -/
theorem actual_log_cusp_complex_eigen_equation {m : WithTop ℕ∞} (hm : 2 ≤ m)
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (β : ℂ)
    (hSmooth : ContDiffOn ℝ m (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hPDE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      β * u (OrbitSurface.projection Γ z)) :
    let v := actualLogCuspPullback Γ u P Y hY
    ContDiff ℝ m v ∧ ∀ r t : ℝ,
      radialPartial (radialPartial v) (r,t)-radialPartial v (r,t) +
        (Y*Real.exp r)^2 • angularPartial (angularPartial v) (r,t) = (-β) • v (r,t) := by
  obtain ⟨hV, hEq⟩ := actual_log_cusp_complex_eigen_equation_on Γ hm u P Y hY β
    hSmooth univ (fun r _ t => hPDE (P • logarithmicCuspPoint Y hY (r,t)))
  exact ⟨hV, fun r t => hEq r (mem_univ r) t⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Smoothness and the exact cusp Laplacian are transported on the same
source by Möbius invariance of the proved differential expression. -/
private theorem log_cusp_eigen_equation_of_contDiff {m : WithTop ℕ∞} (hm : 2 ≤ m)
    (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (β : ℝ)
    (hSmooth : ContDiffOn ℝ m (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hPDE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      (β : ℂ) * u (OrbitSurface.projection Γ z)) :
    let v := actualLogCuspPullback Γ u P Y hY
    ContDiff ℝ m v ∧ ∀ r t : ℝ,
      radialPartial (radialPartial v) (r,t)-radialPartial v (r,t) +
        (Y*Real.exp r)^2 • angularPartial (angularPartial v) (r,t) = (-β) • v (r,t) := by
  simpa only [Complex.real_smul,Complex.ofReal_neg,smul_eq_mul] using
    actual_log_cusp_complex_eigen_equation Γ hm u P Y hY (β : ℂ) hSmooth hPDE

/-- Smoothness and the exact cusp Laplacian are transported on the same
source by Möbius invariance of the proved differential expression. -/
theorem actual_log_cusp_eigen_equation (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (β : ℝ) (hu : ActualPDE.IsEigenSection Γ β u) :
    let v := actualLogCuspPullback Γ u P Y hY
    ContDiff ℝ (⊤ : ℕ∞) v ∧ ∀ r t : ℝ,
      radialPartial (radialPartial v) (r,t)-radialPartial v (r,t) +
        (Y*Real.exp r)^2 • angularPartial (angularPartial v) (r,t) = (-β) • v (r,t) :=
  log_cusp_eigen_equation_of_contDiff Γ (by simp) u P Y hY β hu.1.1 hu.2

/-- The same cusp equation from the original twice differentiable eigenfunction. -/
theorem actual_log_cusp_eigen_equation_c2 (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (β : ℝ) (hu : IsC2EigenSection Γ β u) :
    let v := actualLogCuspPullback Γ u P Y hY
    ContDiff ℝ 2 v ∧ ∀ r t : ℝ,
      radialPartial (radialPartial v) (r,t)-radialPartial v (r,t) +
        (Y*Real.exp r)^2 • angularPartial (angularPartial v) (r,t) = (-β) • v (r,t) :=
  log_cusp_eigen_equation_of_contDiff Γ le_rfl u P Y hY β hu.1.1 hu.2

/-- The area density is included exactly by the conjugating weight. -/
def cuspModeWeight (Y r : ℝ) : ℝ := Real.sqrt (1/Y) * Real.exp (-r/2)

theorem cusp_mode_weight_sq (Y : ℝ) (hY : 0<Y) (r : ℝ) :
    cuspModeWeight Y r ^ 2 = (Y*Real.exp r)⁻¹ := by
  unfold cuspModeWeight
  rw [mul_pow,Real.sq_sqrt (by positivity),pow_two,←Real.exp_add,
    show -r/2+ -r/2= -r by ring,Real.exp_neg,mul_inv_rev,one_div,mul_comm]

private theorem hasDerivAt_cusp_mode_weight (Y r : ℝ) :
    HasDerivAt (cuspModeWeight Y) ((-1/2:ℝ)*cuspModeWeight Y r) r := by
  have hLinear : HasDerivAt (fun x : ℝ => -x/2) (-1/2:ℝ) r := (hasDerivAt_id r).neg.div_const 2
  have h := ((Real.hasDerivAt_exp (-r/2)).comp r hLinear).const_mul (Real.sqrt (1/Y))
  convert h using 1
  · funext x
    simp only [cuspModeWeight,Function.comp_apply]
  · unfold cuspModeWeight
    ring

/-- The actual conjugated cusp mode has the original repulsive potential
k² + (2πmY)² exp(2r) on the full radial half-line. -/
theorem actual_log_cusp_conjugated_mode_c2 (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (γ : Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℝ) (hu : IsC2EigenSection Γ (1/4-k^2) u) (m : ℤ) :
    let a := actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) m
    let b := fun r => cuspModeWeight Y r • a r
    Differentiable ℝ b ∧ Differentiable ℝ (deriv b) ∧
      ∀ r, deriv (deriv b) r = (k^2+4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2) • b r := by
  dsimp only
  let f := actualLogCuspPullback Γ u P Y hY
  let a := actualRadialCoefficient f m
  let b := fun r => cuspModeWeight Y r • a r
  obtain ⟨hf,hPDE⟩ := actual_log_cusp_eigen_equation_c2 Γ u P Y hY _ hu
  have ha₁ := contDiff_actualRadialCoefficient f (hf.of_le (by norm_num)) m
  have hD : deriv a = actualRadialCoefficient (radialPartial f) m := by
    funext r
    exact (hasDerivAt_actualRadialCoefficient f (hf.of_le (by norm_num)) m r).deriv
  have hf₁ : ContDiff ℝ 1 (radialPartial f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have ha : Differentiable ℝ a := ha₁.differentiable (by simp)
  have ha' : Differentiable ℝ (deriv a) := hD ▸
    (contDiff_actualRadialCoefficient _ hf₁ m).differentiable (by simp)
  have hd (r : ℝ) := ((hasDerivAt_cusp_mode_weight Y r).smul (ha r).hasDerivAt)
  have hb : deriv b = fun r => cuspModeWeight Y r • deriv a r + ((-1/2:ℝ)*cuspModeWeight Y r) • a r :=
    funext (fun r => (hd r).deriv)
  have hdd (r : ℝ) :=
    (((hasDerivAt_cusp_mode_weight Y r).smul (ha' r).hasDerivAt).add
      (((hasDerivAt_cusp_mode_weight Y r).const_mul (-1/2:ℝ)).smul (ha r).hasDerivAt))
  refine ⟨fun r => (hd r).differentiableAt,?_,?_⟩
  · rw [hb]
    exact fun r => (hdd r).differentiableAt
  intro r
  have h := cusp_mode_projection_c2 Y _ f hf m r (actual_log_cusp_periodic Γ u P Y hY γ hFrame r)
    (hPDE r)
  change deriv (deriv a) r-deriv a r =
    (4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2-(1/4-k^2)) • a r at h
  change deriv (deriv b) r = _ • b r
  have he : HasDerivAt (fun w => cuspModeWeight Y w • deriv a w +
      ((-1/2:ℝ)*cuspModeWeight Y w) • a w)
      (cuspModeWeight Y r • deriv (deriv a) r + ((-1/2:ℝ)*cuspModeWeight Y r) • deriv a r +
        (((-1/2:ℝ)*cuspModeWeight Y r) • deriv a r +
          ((-1/2:ℝ)*((-1/2:ℝ)*cuspModeWeight Y r)) • a r)) r := hdd r
  rw [hb,he.deriv]
  simp only [b,Complex.real_smul] at h ⊢
  push_cast at h ⊢
  linear_combination (cuspModeWeight Y r:ℂ)*h

/-- The actual conjugated cusp mode has the original repulsive potential
k² + (2πmY)² exp(2r) on the full radial half-line. -/
theorem actual_log_cusp_conjugated_mode (u : ActualPDE.Surface Γ → ℂ) (P : SL(2,ℝ))
    (Y : ℝ) (hY : 0<Y) (γ : Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (k : ℝ) (hu : ActualPDE.IsEigenSection Γ (1/4-k^2) u) (m : ℤ) :
    let a := actualRadialCoefficient (actualLogCuspPullback Γ u P Y hY) m
    let b := fun r => cuspModeWeight Y r • a r
    Differentiable ℝ b ∧ Differentiable ℝ (deriv b) ∧
      ∀ r, deriv (deriv b) r = (k^2+4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2) • b r :=
  actual_log_cusp_conjugated_mode_c2 Γ u P Y hY γ hFrame k (isC2EigenSection_of_smooth Γ hu) m

end WP.V5.Spectral.FunnelModes
