import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenQuotient
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.InitialGreenHyperbolicEuler
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.SLParabolicCompatibility
import Papers.WP.Proof.Geometry.MargulisFrame

/-! Original deck classes in the real-initial relative Green diagonal.
The full actual parabolic contribution is removed pointwise before
integration over the original fundamental domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.ActualCuspCountProof

private def parabolicDeck (Γ : Subgroup SL(2,ℝ)) : Set Γ :=
  {a | (a:SL(2,ℝ)).val.IsParabolic}

private def hyperbolicDeck (Γ : Subgroup SL(2,ℝ)) : Set Γ :=
  {a | 2 < |Matrix.trace (a:SL(2,ℝ)).val|}

private theorem deck_sum_partition (Γ : Subgroup SL(2,ℝ)) [IsCancelSMul Γ ℍ]
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (F : Γ→E) (hF : Summable F) :
    (∑' a,F a)=F 1+(∑' a : parabolicDeck Γ,F a.val)+(∑' a : hyperbolicDeck Γ,F a.val) := by
  classical
  let P := parabolicDeck Γ
  let H := hyperbolicDeck Γ
  let Z := ({1}:Set Γ)
  have hOneP : (1:Γ)∉P := by
    intro h
    exact h.1 ⟨1,by simp⟩
  have hOneH : (1:Γ)∉H := by
    change ¬(2 < |Matrix.trace (1:SL(2,ℝ)).val|)
    norm_num [Matrix.trace,Fin.sum_univ_two]
  have hEq : F=fun a => Z.indicator F a+P.indicator F a+H.indicator F a := by
    funext a
    by_cases ha : a=1
    · subst a
      rw [indicator_of_mem (show (1:Γ)∈Z from rfl),indicator_of_notMem hOneP,
        indicator_of_notMem hOneH,add_zero,add_zero]
    rw [indicator_of_notMem (show a∉Z from ha),zero_add]
    rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ a a.property) with ht | ht
    · have hp : a∉P := fun hp => ht.ne' ((sl_parabolic_iff_trace Γ a ha).mp hp)
      rw [indicator_of_notMem hp,indicator_of_mem (show a∈H from ht),zero_add]
    · have hh : a∉H := fun he => (ne_of_gt he) ht.symm
      have hp : a∈P := (sl_parabolic_iff_trace Γ a ha).mpr ht.symm
      rw [indicator_of_mem hp,indicator_of_notMem hh,add_zero]
  have hZ : (∑' a,Z.indicator F a)=F 1 := by
    rw [tsum_eq_single (1:Γ) (fun a ha => indicator_of_notMem (show a∉Z from ha) _),
      indicator_of_mem (show (1:Γ)∈Z from rfl)]
  calc
    _ = ∑' a : Γ, (Z.indicator F a+P.indicator F a+H.indicator F a) :=
      congrArg (fun G : Γ→E => ∑' a,G a) hEq
    _ = _ := by
      rw [((hF.indicator Z).add (hF.indicator P)).tsum_add (hF.indicator H),
        (hF.indicator Z).tsum_add (hF.indicator P),hZ,←tsum_subtype P F,←tsum_subtype H F]

private def originalGreenDeckRow (Γ : Subgroup SL(2,ℝ)) (s : ℝ) (z : ℍ) (a : Γ) : ℝ :=
  (freeHyperbolicGreenProfile (s:ℂ) (dist z (a • z))).re

/-- The exact original parabolic contributions at the physical diagonal,
before taking any spatial integral. -/
def originalParabolicGreenDiagonal (Γ : Subgroup SL(2,ℝ)) (s : ℝ) (z : ℍ) : ℝ :=
  ∑' a : parabolicDeck Γ,originalGreenDeckRow Γ s z a.val

/-- The exact original hyperbolic contributions at the physical diagonal. -/
def originalHyperbolicGreenDiagonal (Γ : Subgroup SL(2,ℝ)) (s : ℝ) (z : ℍ) : ℝ :=
  ∑' a : hyperbolicDeck Γ,originalGreenDeckRow Γ s z a.val

private theorem original_green_deck_diagonal_sum (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (s : ℝ) (hs : 1<s) (z : ℍ) :
    Summable (originalGreenDeckRow Γ s z) := by
  exact (actual_free_green_lift_abs_summable Γ s hs z z).of_norm_bounded
    (fun _ => Complex.abs_re_le_norm _)

/-- The regularized original quotient diagonal has precisely its free,
parabolic and hyperbolic terms at every physical lift. -/
theorem original_relative_green_geometric_diagonal (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (s w : ℝ) (hs : 1<s) (hw : 1<w) (z : ℍ) (c : ℂ) :
    let P := Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s:ℂ) r-
      freeHyperbolicGreenProfile (w:ℂ) r) 0 c
    (orbitRegularizedGreenDifferenceKernel Γ P (OrbitSurface.projection Γ z)
      (OrbitSurface.projection Γ z)).re =
      c.re+(originalParabolicGreenDiagonal Γ s z-originalParabolicGreenDiagonal Γ w z)+
        (originalHyperbolicGreenDiagonal Γ s z-originalHyperbolicGreenDiagonal Γ w z) := by
  intro P
  classical
  let F (a : Γ) := P (dist z (a • z))
  have hD (a : Γ) (ha : a≠1) : dist z (a • z)≠0 := by
    intro he
    apply ha
    apply IsCancelSMul.right_cancel _ _ z
    rw [one_smul]
    exact (dist_eq_zero.mp he).symm
  have hF₁ : F 1=c := by simp [F,P]
  have hFne (a : Γ) (ha : a≠1) : F a=
      freeHyperbolicGreenProfile (s:ℂ) (dist z (a • z))-
        freeHyperbolicGreenProfile (w:ℂ) (dist z (a • z)) :=
    Function.update_of_ne (hD a ha) _ _
  let U (a : Γ) := freeHyperbolicGreenProfile (s:ℂ) (dist z (a • z))-
        freeHyperbolicGreenProfile (w:ℂ) (dist z (a • z))
  have hU : Summable U := (actual_free_green_lift_abs_summable Γ s hs z z).of_norm.sub
    (actual_free_green_lift_abs_summable Γ w hw z z).of_norm
  have hF : Summable F := by
    have hEq : Function.update U 1 c=F := by
      funext a
      by_cases ha : a=1
      · subst a; rw [Function.update_self,hF₁]
      · exact (Function.update_of_ne ha _ _).trans (hFne a ha).symm
    rw [←hEq]
    exact hU.update _ _
  have hR : Summable (fun a => (F a).re) :=
    (Complex.reCLM.hasSum hF.hasSum).summable
  have hPar : (∑' a : parabolicDeck Γ,(F a.val).re)=
      originalParabolicGreenDiagonal Γ s z-originalParabolicGreenDiagonal Γ w z := by
    unfold originalParabolicGreenDiagonal
    have hs' : Summable (fun a : parabolicDeck Γ => originalGreenDeckRow Γ s z a.val) :=
      (original_green_deck_diagonal_sum Γ s hs z).subtype _
    have hw' : Summable (fun a : parabolicDeck Γ => originalGreenDeckRow Γ w z a.val) :=
      (original_green_deck_diagonal_sum Γ w hw z).subtype _
    rw [←hs'.tsum_sub hw']
    apply tsum_congr
    intro a
    have ha : a.val≠1 := by
      intro he
      have hp := a.property
      rw [he] at hp
      exact hp.1 ⟨1,by simp⟩
    rw [hFne a.val ha,Complex.sub_re]
    rfl
  have hHyp : (∑' a : hyperbolicDeck Γ,(F a.val).re)=
      originalHyperbolicGreenDiagonal Γ s z-originalHyperbolicGreenDiagonal Γ w z := by
    unfold originalHyperbolicGreenDiagonal
    have hs' : Summable (fun a : hyperbolicDeck Γ => originalGreenDeckRow Γ s z a.val) :=
      (original_green_deck_diagonal_sum Γ s hs z).subtype _
    have hw' : Summable (fun a : hyperbolicDeck Γ => originalGreenDeckRow Γ w z a.val) :=
      (original_green_deck_diagonal_sum Γ w hw z).subtype _
    rw [←hs'.tsum_sub hw']
    apply tsum_congr
    intro a
    have ha : a.val≠1 := by
      intro he
      have hp : 2 < |Matrix.trace (a.val:SL(2,ℝ)).val| := a.property
      rw [he,Subgroup.coe_one] at hp
      norm_num [Matrix.trace,Fin.sum_univ_two] at hp
    rw [hFne a.val ha,Complex.sub_re]
    rfl
  rw [orbit_regularized_green_difference_projection]
  change Complex.reCLM (∑' a,F a)=_
  rw [Complex.reCLM.map_tsum hF]
  simp only [Complex.reCLM_apply]
  rw [deck_sum_partition Γ _ hR,hF₁,hPar,hHyp]

local instance (a : ℝ≥0) : DiscreteTopology (sourceGroup a) := literalNormalSourceFamily.discrete a
local instance (a : ℝ≥0) : IsCancelSMul (sourceGroup a) ℍ := literalNormalSourceFamily.free a

/-- Finiteness and the Bochner readout of the full actual hyperbolic Green
diagonal on the same original fundamental domain. -/
theorem original_hyperbolic_green_diagonal_integral (a : ℝ≥0) (r : ℝ) (hr : 1<r) :
    let D := OrbitSurface.fundamentalDomain (sourceGroup a)
    IntegrableOn (originalHyperbolicGreenDiagonal (sourceGroup a) r) D ∧
      (∫ z in D,originalHyperbolicGreenDiagonal (sourceGroup a) r z)=(actualHyperbolicGreenMass a r).toReal := by
  intro D
  let Γ := sourceGroup a
  let μ := (volume : Measure ℍ).restrict D
  let R (z : ℍ) := originalHyperbolicGreenDiagonal Γ r z
  have hRow (z : ℍ) (g : hyperbolicDeck Γ) : 0≤originalGreenDeckRow Γ r z g.val := by
    have h : 0<dist z (g.val • z) := by
      apply dist_pos.mpr
      intro he
      have hOne : g.val=1 := IsCancelSMul.right_cancel _ _ z (by rw [one_smul,←he])
      have hTr : 2 < |Matrix.trace (g.val:SL(2,ℝ)).val| := g.property
      rw [hOne,Subgroup.coe_one] at hTr
      norm_num [Matrix.trace,Fin.sum_univ_two] at hTr
    exact free_hyperbolic_green_profile_re_nonneg r _ hr h
  have hM : Measurable R := by
    unfold R originalHyperbolicGreenDiagonal
    refine Measurable.tsum fun g => ?_
    exact Complex.continuous_re.measurable.comp
      ((free_hyperbolic_green_profile_measurable r hr).comp
        ((continuous_id.dist (continuous_const_smul (g.val:SL(2,ℝ)))).measurable))
  have hR (z : ℍ) : 0≤R z := tsum_nonneg (hRow z)
  have hL : (∫⁻ z,ENNReal.ofReal (R z) ∂μ)=actualHyperbolicGreenMass a r := by
    apply lintegral_congr
    intro z
    exact ENNReal.ofReal_tsum_of_nonneg (hRow z)
      ((original_green_deck_diagonal_sum Γ r hr z).subtype _)
  have hF : (∫⁻ z,ENNReal.ofReal (R z) ∂μ)<⊤ := by
    rw [hL]
    exact ((actual_initial_euler_logDeriv_eq_hyperbolic_green_mass a r hr).1).lt_top
  have hI : Integrable R μ := ⟨hM.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hR)).mpr hF⟩
  refine ⟨hI,?_⟩
  change (∫ z,R z ∂μ)=(actualHyperbolicGreenMass a r).toReal
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hR) hM.aestronglyMeasurable,hL]

/-- The actual relative diagonal after complete parabolic subtraction
and with only the compact part of the free diagonal retained. -/
def originalCompactRelativeGreenDiagonal (Γ : Subgroup SL(2,ℝ))
    (K : Set ℍ) (s w : ℝ) (c : ℂ) (z : ℍ) : ℝ :=
  let P := Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s:ℂ) r-
    freeHyperbolicGreenProfile (w:ℂ) r) 0 c
  (orbitRegularizedGreenDifferenceKernel Γ P (OrbitSurface.projection Γ z)
    (OrbitSurface.projection Γ z)).re -
    (originalParabolicGreenDiagonal Γ s z-originalParabolicGreenDiagonal Γ w z) -
    Kᶜ.indicator (fun _ => c.re) z

/-- On the original fundamental domain the full compact-identity,
parabolic-subtracted diagonal has the exact relative geometric integral. -/
theorem original_real_relative_geometric_integral (a : ℝ≥0)
    (s w : ℝ) (hs : 1<s) (hw : 1<w) (c : ℂ) (K : Set ℍ) (hK : MeasurableSet K)
    (hFin : ((volume : Measure ℍ).restrict (OrbitSurface.fundamentalDomain (sourceGroup a))) K≠⊤) :
    let D := OrbitSurface.fundamentalDomain (sourceGroup a)
    IntegrableOn (originalCompactRelativeGreenDiagonal (sourceGroup a) K s w c) D ∧
    (∫ z in D,originalCompactRelativeGreenDiagonal (sourceGroup a) K s w c z)=
      c.re*Measure.real ((volume : Measure ℍ).restrict D) K+
      (actualHyperbolicGreenMass a s).toReal-(actualHyperbolicGreenMass a w).toReal := by
  intro D
  classical
  let Γ := sourceGroup a
  let μ := (volume : Measure ℍ).restrict D
  let I (z : ℍ) := K.indicator (fun _ => c.re) z
  let S := originalHyperbolicGreenDiagonal Γ s
  let W := originalHyperbolicGreenDiagonal Γ w
  have hI : Integrable I μ := integrable_indicator_iff hK |>.mpr
    (integrableOn_const hFin)
  obtain ⟨hS,hSE⟩ := original_hyperbolic_green_diagonal_integral a s hs
  obtain ⟨hW,hWE⟩ := original_hyperbolic_green_diagonal_integral a w hw
  have hExact (z : ℍ) : originalCompactRelativeGreenDiagonal Γ K s w c z=I z+S z-W z := by
    dsimp only [originalCompactRelativeGreenDiagonal, I]
    rw [original_relative_green_geometric_diagonal Γ s w hs hw z c]
    by_cases hz : z∈K <;> simp [hz,S,W] <;> ring
  have hEquiv : originalCompactRelativeGreenDiagonal Γ K s w c=fun z => I z+S z-W z := funext hExact
  rw [hEquiv]
  refine ⟨(hI.add hS).sub hW,?_⟩
  change (∫ z,I z+S z-W z ∂μ)=_
  have hSum : (∫ z,I z+S z ∂μ)=(∫ z,I z ∂μ)+(∫ z,S z ∂μ) := integral_add hI hS
  have hDif : (∫ z,I z+S z-W z ∂μ)=(∫ z,I z+S z ∂μ)-(∫ z,W z ∂μ) :=
    integral_sub (hI.add hS) hW
  rw [hDif,hSum,hSE,hWE]
  have hRead : (∫ z,I z ∂μ)=c.re*Measure.real μ K := by
    dsimp only [I]
    rw [integral_indicator hK,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]
    rfl
  rw [hRead]

end WP.V5.Spectral.SchulzeExact
