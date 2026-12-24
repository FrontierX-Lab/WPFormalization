import Papers.WP.Proof.Spectral.EisensteinConstantTerm.DeepCuspFrames
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.HeightEigenEquation

/-! Smooth cutoff profiles descend in the exact original cusp by summing
over the original left periods. Near any point only one term can survive. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Metric
open scoped Topology ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.FermiCollar (moebiusComplex)

variable (Γ : Subgroup SL(2,ℝ)) (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

private theorem coset_mul_eq (g d f : Γ) (h : leftPeripheralCoset Γ C j d = leftPeripheralCoset Γ C j f) :
    leftPeripheralCoset Γ C j (d*g) = leftPeripheralCoset Γ C j (f*g) := by
  obtain ⟨m,hm⟩ := (leftPeripheralCoset_eq_iff Γ C j d f).mp h
  exact (leftPeripheralCoset_eq_iff Γ C j _ _).mpr ⟨m,by rw [hm,mul_assoc]⟩

private def cuspCosetRight (g : Γ) (q : CuspCosets Γ C j) : CuspCosets Γ C j :=
  leftPeripheralCoset Γ C j (q.out*g)

private theorem cuspCosetRight_mk (g d : Γ) :
    cuspCosetRight Γ C j g (leftPeripheralCoset Γ C j d) = leftPeripheralCoset Γ C j (d*g) :=
  coset_mul_eq Γ C j g _ _ (Quotient.out_eq _)

private def cuspCosetRightEquiv (g : Γ) : CuspCosets Γ C j ≃ CuspCosets Γ C j where
  toFun := cuspCosetRight Γ C j g
  invFun := cuspCosetRight Γ C j g⁻¹
  left_inv q := by
    change cuspCosetRight Γ C j g⁻¹ (leftPeripheralCoset Γ C j (q.out*g)) = q
    rw [cuspCosetRight_mk,mul_assoc,mul_inv_cancel,mul_one]
    exact Quotient.out_eq q
  right_inv q := by
    change cuspCosetRight Γ C j g (leftPeripheralCoset Γ C j (q.out*g⁻¹)) = q
    rw [cuspCosetRight_mk,mul_assoc,inv_mul_cancel,mul_one]
    exact Quotient.out_eq q

/-- The exact periodized profile upstairs, in the natural left peripheral indexing. -/
def cuspProfileUpstairs (φ : ℝ → ℂ) (z : ℍ) : ℂ :=
  ∑' q : CuspCosets Γ C j, φ (cuspCosetHeight Γ C j q z)

private theorem cuspProfileUpstairs_invariant (φ : ℝ → ℂ) (g : Γ) (z : ℍ) :
    cuspProfileUpstairs Γ C j φ (g • z) = cuspProfileUpstairs Γ C j φ z := by
  unfold cuspProfileUpstairs
  rw [←(cuspCosetRightEquiv Γ C j g).tsum_eq (fun q => φ (cuspCosetHeight Γ C j q z))]
  congr 1
  funext q
  congr 1
  change cuspCosetHeight Γ C j q (g • z) = cuspCosetHeight Γ C j (leftPeripheralCoset Γ C j (q.out*g)) z
  rw [cuspCosetHeight_mk]
  change ((C.scaling j)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • (g.val • z)).im =
    ((C.scaling j)⁻¹ • (q.out.val * g.val) • z).im
  rw [mul_smul]

/-- The periodized cutoff profile descends to the same actual quotient. -/
def cuspProfile (φ : ℝ → ℂ) (w : ActualPDE.Surface Γ) : ℂ :=
  cuspProfileUpstairs Γ C j φ ((OrbitSurface.projection_surjective Γ w).choose)

@[simp]
theorem cuspProfile_projection (φ : ℝ → ℂ) (z : ℍ) :
    cuspProfile Γ C j φ (OrbitSurface.projection Γ z) = cuspProfileUpstairs Γ C j φ z := by
  let u := (OrbitSurface.projection_surjective Γ (OrbitSurface.projection Γ z)).choose
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ z u).mp
    (OrbitSurface.projection_surjective Γ (OrbitSurface.projection Γ z)).choose_spec.symm
  change cuspProfileUpstairs Γ C j φ u = _
  rw [←hg,cuspProfileUpstairs_invariant]

variable [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
theorem eventually_cuspCosetHeight_below {T : ℝ} (hT : C.height j < T) (z : ℍ) :
    ∀ᶠ w in 𝓝 z, ∀ q : CuspCosets Γ C j,
      cuspCosetHeight Γ C j q z ≤ C.height j → cuspCosetHeight Γ C j q w < T := by
  have hReal : ∀ᶠ r : ℝ in 𝓝 0, C.height j * Real.exp r < T :=
    (continuous_const.mul Real.continuous_exp).continuousAt.eventually_lt continuousAt_const
      (by simpa using hT)
  have hDist : Tendsto (fun w : ℍ => dist w z) (𝓝 z) (𝓝 0) := by
    have hc : Continuous (fun w : ℍ => dist w z) := continuous_id.dist continuous_const
    simpa only [ContinuousAt,dist_self] using hc.continuousAt (x := z)
  filter_upwards [hDist.eventually hReal] with w hw q hq
  exact ((cuspCosetHeight_le_exp_dist Γ C j q w z).trans
    (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le)).trans_lt hw

/-- Near each native upstairs point the original cutoff wave is either
identically zero or a single fixed original framed profile. -/
theorem cuspProfileUpstairs_eventually_zero_or_single (φ : ℝ → ℂ) {T : ℝ}
    (hT : C.height j < T) (hφ : ∀ y ≤ T, φ y = 0) (z : ℍ) :
    (cuspProfileUpstairs Γ C j φ =ᶠ[𝓝 z] (fun _ => 0)) ∨
      ∃ q : CuspCosets Γ C j, C.height j < cuspCosetHeight Γ C j q z ∧
        cuspProfileUpstairs Γ C j φ =ᶠ[𝓝 z] (fun w => φ (cuspCosetHeight Γ C j q w)) := by
  classical
  by_cases h : ∃ q : CuspCosets Γ C j, C.height j < cuspCosetHeight Γ C j q z
  · obtain ⟨q,hq⟩ := h
    refine Or.inr ⟨q,hq,?_⟩
    filter_upwards [eventually_cuspCosetHeight_below Γ C j hT z] with w hw
    exact tsum_eq_single q fun r hr => hφ _ (hw r (le_of_not_gt fun hR =>
      hr (deep_cuspCosetHeight_unique Γ C j hR hq))).le
  · refine Or.inl ?_
    filter_upwards [eventually_cuspCosetHeight_below Γ C j hT z] with w hw
    have hF (q : CuspCosets Γ C j) : φ (cuspCosetHeight Γ C j q w) = 0 :=
      hφ _ (hw q (le_of_not_gt fun hq => h ⟨q,hq⟩)).le
    simp only [cuspProfileUpstairs,hF,tsum_zero]

/-- On a particular actual deep chart the periodized value is exactly its
own native profile, regardless of the chosen normalized horizontal coordinate. -/
theorem cuspProfile_deep_horocycle (φ : ℝ → ℂ) {T : ℝ} (hT : C.height j < T)
    (hφ : ∀ y ≤ T, φ y = 0) (x : ℝ) (y : {y : ℝ // 0 < y}) (hy : C.height j < y.val) :
    cuspProfile Γ C j φ (Cusps.horocyclePoint Γ (C.scaling j) x y) = φ y.val := by
  rw [Cusps.horocyclePoint,cuspProfile_projection]
  let q := leftPeripheralCoset Γ C j 1
  have hq : cuspCosetHeight Γ C j q (C.scaling j • Cusps.upperPoint x y) = y.val := by
    dsimp only [q]
    rw [cuspCosetHeight_mk]
    simp [Cusps.upperPoint]
  change (∑' r, φ (cuspCosetHeight Γ C j r (C.scaling j • Cusps.upperPoint x y))) = _
  rw [tsum_eq_single q, hq]
  intro r hr
  exact hφ _ ((le_of_not_gt fun hR => hr (deep_cuspCosetHeight_unique Γ C j hR (hq.symm ▸ hy))).trans hT.le)

/-- Periodization preserves smoothness on the original upper half-plane
chart, since all other actual cosets vanish simultaneously on a neighborhood. -/
theorem cuspProfile_zeroExtendedLift_smooth (φ : ℝ → ℂ) {T : ℝ} (hT : C.height j < T)
    (hφ : ∀ y ≤ T, φ y = 0) (hS : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (cuspProfile Γ C j φ))
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  let w : ℍ := ⟨z,hz⟩
  let f := ActualPDE.zeroExtendedLift Γ (cuspProfile Γ C j φ)
  have hLift (u : ℍ) : f (u : ℂ) = cuspProfileUpstairs Γ C j φ u := by
    simp only [f,ActualPDE.zeroExtendedLift,dite_eq_left (show 0 < (u : ℂ).im from u.im_pos)]
    exact cuspProfile_projection Γ C j φ u
  have hMap : map ((↑) : ℍ → ℂ) (𝓝 w) = 𝓝 z :=
    UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq w
  rcases cuspProfileUpstairs_eventually_zero_or_single Γ C j φ hT hφ w with hZero|⟨q,_,hSingle⟩
  · have hEv : f =ᶠ[𝓝 z] (fun _ : ℂ => 0) := by
      rw [←hMap,Filter.EventuallyEq,Filter.eventually_map]
      exact hZero.mono fun u hu => (hLift u).trans hu
    exact (contDiffAt_const.congr_of_eventuallyEq hEv).contDiffWithinAt
  · let A := Matrix.SpecialLinearGroup.mapGL ℝ ((C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ)))
    let g (u : ℂ) := φ (moebiusComplex A u).im
    have hA : 0 < A.val.det := by simp [A]
    have hM : ContDiffAt ℝ (⊤ : ℕ∞) (moebiusComplex A) z :=
      (UpperHalfPlane.analyticAt_smul hA w).contDiffAt.restrict_scalars ℝ
    have hG : ContDiffAt ℝ (⊤ : ℕ∞) g z := by
      exact hS.contDiffAt.comp z (Complex.imCLM.contDiff.contDiffAt.comp z hM)
    have hEv : f =ᶠ[𝓝 z] g := by
      rw [←hMap,Filter.EventuallyEq,Filter.eventually_map]
      refine hSingle.mono fun u hu => (hLift u).trans (hu.trans ?_)
      have hVal : moebiusComplex A (u : ℂ) = ((A • u : ℍ) : ℂ) := by simp [moebiusComplex]
      change φ (cuspCosetHeight Γ C j q u) = φ (moebiusComplex A (u : ℂ)).im
      rw [hVal]
      change φ (((C.scaling j)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • u).im) =
        φ (((((C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ))) • u) : ℍ).im)
      rw [mul_smul]
    exact (hG.congr_of_eventuallyEq hEv).contDiffWithinAt

#print axioms cuspProfile_projection
#print axioms cuspProfileUpstairs_eventually_zero_or_single
#print axioms cuspProfile_deep_horocycle
#print axioms cuspProfile_zeroExtendedLift_smooth

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
