import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingTrialCount
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.NativeFunnelGraphTrial

/-! The deterministic count in (K.18) on a single original surface. The
isolation event is the geometric input from (K.11)–(K.12). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Finset MeasureTheory Filter
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.CutNeighborhood WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.External WP.External.HyperbolicPacking
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ReferenceCutModel
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

/-- The verified bound on the combined physical area of the cutoffs in (K.17). -/
def movingFunnelSupportArea {n : ℕ} (s : Fin n → Waist) (g : ℕ) (c : ℝ) : ℝ :=
  ∑ i, (2*Real.pi + (s i).val * Real.sinh (edgeRadius g c + edgeTransition c))

private theorem inner_le_energy_add_residual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (p q : E) (β : ℝ) :
    (inner ℂ p q).re ≤ β * ‖p‖^2 + ‖p‖ * ‖q-β • p‖ := by
  have h := (Complex.re_le_norm (inner ℂ p (q-β • p))).trans (norm_inner_le_norm (𝕜 := ℂ) _ _)
  have he : (inner ℂ p (β • p)).re = β * ‖p‖^2 := by
    rw [← Complex.coe_smul, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show (inner ℂ p p).re = ‖p‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  have heq : q = β • p + (q-β • p) := by abel
  calc
    (inner ℂ p q).re = β * ‖p‖^2 + (inner ℂ p (q-β • p)).re := by
      conv_lhs => rw [heq]
      rw [inner_add_right, Complex.add_re, he]
    _ ≤ _ := add_le_add_right h _

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]

/-- (K.18), before taking probabilities, for the indexed actual transplanted
cutoffs. Quantities controlling both losses have the original numerical scales. -/
theorem actual_native_K18_count_of_joint_trials {n : ℕ}
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Δ)))
    (hArea : 0 < (ActualPDE.surfaceArea Δ).real univ)
    (FF : ActualFunnelFamily) (s : Fin n → Waist)
    (F : Fin n → Finset (Classes.Primitive Δ)) (z : Fin n → ℍ)
    (g : ℕ) (c a η : ℝ) (hc : 0 < c) (ha : 0 < a) (hη : 0 < η)
    (ht : 0 < 1/4 - a*c^2)
    (hDef : ∀ i, (a+η)*c^2 ≤ 1/4 - actualFunnelEnergy FF (s i))
    (hInj : Function.Injective (jointNeighborhoodProjection Δ F z (fun _ => edgeGoodRadius g c)))
    (hMass : Real.exp (-2 * Real.sqrt (a+η) * (2+Real.sqrt (c*Real.log g))) ≤ 3/4)
    (hResidual : (4 * Real.sqrt 40 * uniformFunnelCutoffConstant) *
      Real.exp (-Real.sqrt (a+η)*(2+Real.sqrt (c*Real.log g))) ≤ η/4)
    (hSmall : Real.sqrt (movingFunnelSupportArea s g c / (ActualPDE.surfaceArea Δ).real univ) < 1)
    (hShift : 2*(1/4-a*c^2) *
      Real.sqrt (movingFunnelSupportArea s g c / (ActualPDE.surfaceArea Δ).real univ) ≤ η/2*c^2)
    (hTrials : ∀ i, ActualNativeMovingFunnelTrial Δ
      (ambientMap Δ (F i) (z i) '' coreNeighborhood Δ (F i) (z i) (edgeGoodRadius g c))
      g c (a+η) (actualFunnelEnergy FF (s i)) (s i).val) :
    (n : ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian Δ hG) (Ioc 0 (1/4-a*c^2)) := by
  classical
  let μ := ActualPDE.surfaceArea Δ
  let V (i : Fin n) := ambientMap Δ (F i) (z i) '' coreNeighborhood Δ (F i) (z i) (edgeGoodRadius g c)
  let E (i : Fin n) := actualFunnelEnergy FF (s i)
  let R := edgeRadius g c
  let l := edgeTransition c
  let T := 2 + Real.sqrt (c*Real.log g)
  let A := movingFunnelSupportArea s g c
  let t : ℝ := 1/4-a*c^2
  let t' : ℝ := 1/4-(a+η/2)*c^2
  have hδ : 0 < a+η := add_pos ha hη
  have hT : 0 < T := by dsimp only [T]; linarith [Real.sqrt_nonneg (c*Real.log g)]
  have hR : 0 ≤ R := (div_pos hT hc).le
  have hl : 0 ≤ l := (inv_pos.mpr hc).le
  have hcR : c * R = T := by dsimp only [R,edgeRadius,T]; field_simp
  change ∀ i, ActualNativeMovingFunnelTrial Δ (V i) g c (a+η) (E i) (s i).val at hTrials
  simp only [ActualNativeMovingFunnelTrial] at hTrials
  choose p q B hGpair hB hBV hP hQ hBA hLower hUpper hErr _hVArea _hGround using hTrials
  let S := ⋃ i, B i
  have hS : MeasurableSet S := MeasurableSet.iUnion hB
  have hLimits (i : Fin n) : 0 ≤ 2*Real.pi + (s i).val * Real.sinh (R+l) :=
    add_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (mul_nonneg (s i).property.le (Real.sinh_nonneg_iff.mpr (add_nonneg hR hl)))
  have hBound : μ.real S ≤ A := by
    have hμ : μ S ≤ ENNReal.ofReal A := by
      refine (measure_iUnion_le B).trans ?_
      dsimp only [A,movingFunnelSupportArea]
      rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ => hLimits i)]
      exact sum_le_sum fun i _ => (hBA i).trans_eq
        (ENNReal.ofReal_add (mul_nonneg (by norm_num) Real.pi_pos.le)
          (mul_nonneg (s i).property.le (Real.sinh_nonneg_iff.mpr (add_nonneg hR hl)))).symm
    simpa only [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ A from sum_nonneg fun i _ => hLimits i)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
  let α := Real.sqrt (μ.real S / μ.real univ)
  have hα : α ≤ Real.sqrt (A / μ.real univ) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hBound hArea.le)
  have hαSmall : α < 1 := hα.trans_lt hSmall
  have hαShift : 2*t*α ≤ η/2*c^2 :=
    (mul_le_mul_of_nonneg_left hα (mul_nonneg (by norm_num) ht.le)).trans hShift
  have hGap : t' ≤ t * (1-α)^2 := by
    have hn := mul_nonneg ht.le (sq_nonneg α)
    dsimp only [t']
    dsimp only [t] at hαShift hn ⊢
    nlinarith only [hαShift, hn]
  have hHalf (i : Fin n) : 1/2 ≤ ‖p i‖ := by
    let k := Real.sqrt (1/4-E i)
    have hk : 0 ≤ k := Real.sqrt_nonneg _
    have hk': Real.sqrt (a+η) * c ≤ k := by
      apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hc.le) hk).mp
      rw [mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt]
      · exact hDef i
      · exact sub_nonneg.mpr (actual_funnel_energy_bounds FF (s i)).2.le
    have hExp : Real.exp (-2*k*R) ≤ 3/4 := by
      apply le_trans (Real.exp_le_exp.mpr ?_) hMass
      have hProd := mul_le_mul_of_nonneg_right hk' hR
      rw [mul_assoc,hcR] at hProd
      linarith only [hProd]
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg (p i))).mp
    linarith only [hLower i,hExp]
  have hNonzero (i : Fin n) : p i ≠ 0 := by
    apply norm_pos_iff.mp
    linarith [hHalf i]
  have hRayleigh (i : Fin n) : (inner ℂ (p i) (q i)).re ≤ t' * ‖p i‖^2 := by
    have hc2 : 0 < c^2 := sq_pos_of_pos hc
    have hE₁ := (div_le_iff₀ hc2).mp ((hErr i).trans hResidual)
    have hE₂ : η/4*c^2 ≤ (η/2)*c^2*‖p i‖ := by
      nlinarith only [mul_le_mul_of_nonneg_left (hHalf i) (mul_nonneg (div_nonneg hη.le (by norm_num : 0 ≤ (2 : ℝ))) hc2.le)]
    have hE₃ := mul_le_mul_of_nonneg_left (hE₁.trans hE₂) (norm_nonneg (p i))
    have hBE : E i + η/2*c^2 ≤ t' := by
      dsimp only [t']
      nlinarith only [hDef i]
    calc
      _ ≤ E i*‖p i‖^2 + ‖p i‖*‖q i - E i • p i‖ := inner_le_energy_add_residual (p i) (q i) (E i)
      _ ≤ (E i + η/2*c^2)*‖p i‖^2 := by linarith only [hE₃]
      _ ≤ _ := mul_le_mul_of_nonneg_right hBE (sq_nonneg _)
  have hSᵢ (i : Fin n) : B i ⊆ S := Set.subset_iUnion B i
  have hDis := ((joint_projection_injective_iff Δ F z _).mp hInj).2
  exact disjoint_centered_actual_trial_count Δ hG hnc t t' ht
    (by dsimp only [t]; linarith [mul_pos ha (sq_pos_of_pos hc)]) S hS hArea hαSmall hGap p q
    hGpair hNonzero hRayleigh V hDis
    (fun i => (hP i).mono (fun _ h hv => h (fun hx => hv (hBV i hx)))) hQ
    (fun i => (hP i).mono (fun _ h hs => h (fun hx => hs (hSᵢ i hx))))

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

/-- The deterministic original finite-cut implication in (K.18). Every
trial is constructed on the actual surface, and the retained indices are
exactly the pants indices in the joint neighborhood. -/
theorem actual_native_K18_count_of_original_pants_family {n : ℕ}
    (D : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Δ)))
    (hArea : 0 < (ActualPDE.surfaceArea Δ).real univ)
    (Γ : Fin n → SurfaceGroup) (l : ∀ i, SL2Lift (Deck (Γ i)))
    (F : Fin n → Finset (Classes.Primitive Δ))
    (hs : ∀ i, ∀ d ∈ F i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ d).axis)
      (Ico 0 (Classes.length Δ d)))
    (hd : ∀ i, ∀ d ∈ F i, ∀ e ∈ F i, d ≠ e → Disjoint (Classes.trace Δ d) (Classes.trace Δ e))
    (z : Fin n → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ (F i))
    (hgroup : ∀ i, pieceGroup Δ (F i) (z i) = (l i).group)
    (hdomain : ∀ i, pieceDomain Δ (F i) (z i) = CoreCover.coreDomain (Γ i).val.group)
    (Q : ∀ i, PeripheralSystem (Γ i) 2) (bd : ∀ i, BoundarySystem (Γ i) 1)
    (B : CofiniteSurfaceGroup) (P : PeripheralSystem B.val 3) (pants : ReferencePants B P 0)
    (hg : ∀ i, OriginalBD.geometricGenus Δ (F i) (z i) (hz i) (measure_ne_top _ _) (hs i) (hd i) = 0)
    (g : ℕ) (c a η : ℝ) (hc' : 0 < c) (ha : 0 < a) (hη : 0 < η) (ht : 0 < 1/4 - a*c^2)
    (hDef : ∀ i, (a+η)*c^2 ≤ 1/4 - actualFunnelEnergy FF ⟨(bd i).lengths 0,(bd i).lengths_pos 0⟩)
    (hInj : Function.Injective (jointNeighborhoodProjection Δ F z (fun _ => edgeGoodRadius g c)))
    (hMass : Real.exp (-2 * Real.sqrt (a+η) * (2+Real.sqrt (c*Real.log g))) ≤ 3/4)
    (hResidual : (4 * Real.sqrt 40 * uniformFunnelCutoffConstant) *
      Real.exp (-Real.sqrt (a+η)*(2+Real.sqrt (c*Real.log g))) ≤ η/4) :
    let s (i : Fin n) : Waist := ⟨(bd i).lengths 0,(bd i).lengths_pos 0⟩
    Real.sqrt (movingFunnelSupportArea s g c / (ActualPDE.surfaceArea Δ).real univ) < 1 →
    2*(1/4-a*c^2)*Real.sqrt (movingFunnelSupportArea s g c / (ActualPDE.surfaceArea Δ).real univ) ≤ η/2*c^2 →
    (n : ℝ≥0∞) ≤ pointSpectralMeasure (ActualOperator.laplacian Δ hG) (Ioc 0 (1/4-a*c^2)) := by
  dsimp only
  intro hSmall hShift
  let s (i : Fin n) : Waist := ⟨(bd i).lengths 0,(bd i).lengths_pos 0⟩
  apply actual_native_K18_count_of_joint_trials Δ hG hnc hArea FF s F z g c a η hc' ha hη ht
    hDef hInj hMass hResidual hSmall hShift
  intro i
  have hi := ((joint_projection_injective_iff Δ F z _).mp hInj).1 i
  exact actual_native_K17_trial_of_original_pants_cut D M N FF hs03 (Γ i) (l i) Δ (measure_ne_top _ _)
    (F i) (hs i) (hd i) (z i) (hz i) (hgroup i) (hdomain i) (Q i) (bd i) B P pants (hg i)
    g c (a+η) hc' (add_pos ha hη) (hDef i) hi

end WP.V5.Stage1.LiteralCutTransplant
