import Papers.WP.Proof.Spectral.CriticalScattering.SourceTarget
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalMeromorphicScatteringFamily
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalScatteringFunctionalEquation
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalGraphPoleRemoval
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialScatteringSymmetry
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScatteringGraphAverageIdentification
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalScatteringHeightOne
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalScatteringReflection
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.HeightOneCutoffVanishing

/-! Original width-one scattering on the critical line of the physical Eisenstein wave. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
open Filter MeasureTheory Metric Set
open scoped MatrixGroups UpperHalfPlane ENNReal Topology ComplexConjugate
namespace WP.V5.Stage1.RegularizedHeat.CriticalScatteringClassical
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.CriticalScatteringProposal
open WP.V5.Stage1.RegularizedHeat.SourceProposal EisensteinConstantTerm ActualOperator
open WP.Geometry.HyperbolicModel

/-- No phase/pole/eigenspace count or WP/limit conclusion is licensed. -/
theorem actual_critical_scattering_positive
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (_hpositive : 0<C.count) : ClassicalActualCriticalScatteringTarget Γ C E := by
  classical
  intro hE hArea
  let hG := closedDifferentialGraph_singleValued Γ
  obtain ⟨T,hT,hCut⟩ := exists_native_cutoff_zero_on_height_one_periods Γ C hE
  let d : ℝ := 1/(2*Real.sinh (1/4))
  let Y := max 0 (max (T + 1) d) + 1
  have hY : 0 < Y := by dsimp [Y]; linarith [le_max_left (0 : ℝ) (max (T + 1) d)]
  have hYT : T + 1 ≤ Y := by
    dsimp only [Y]
    linarith [le_max_left (T + 1) d,le_max_right (0 : ℝ) (max (T + 1) d)]
  have hDeep : d < Y := by
    dsimp only [Y]
    linarith [le_max_right (T + 1) d,le_max_right (0 : ℝ) (max (T + 1) d)]
  obtain ⟨B,P,F,hB,hP,hF,hGraph,hZero,hForce,hRight⟩ :=
    exists_original_meromorphic_scattering_family Γ C hG hArea E hE hT hYT hY hDeep
  have hPGraph (j : Fin C.count) (s : ℂ) := (hGraph s).mono fun _ hz => hz j
  have hRead (i j : Fin C.count) := exists_original_scattering_average_germ Γ C hG hArea hE i j
    hT hYT hY hDeep (hCut i) (fun s l => B s l j) (hB i j) (fun s => P s j) (hP j)
    (hPGraph j) (fun s => hZero s j) (hRight j)
  choose L hL r hr hLocal hLg using hRead
  have hPoint (j : Fin C.count) := exists_meromorphic_graph_eisenstein_point_evaluations Γ C hG hArea
    E hE j hT (fun s i => B s i j) (fun i => hB i j) (fun s => P s j) (hP j) (hPGraph j) (hRight j)
  choose ℓ hℓ hℓg using hPoint
  let Φ := scatteringMatrix Γ C E
  have hReadCritical (s : ℂ) (hs : s.re = 1/2) (i j : Fin C.count) :
      AnalyticAt ℂ (fun z => Φ z i j) s ∧ (fun z => Φ z i j) =ᶠ[𝓝[≠] s] (fun z => B z i j) := by
    obtain ⟨W,hW,hWg⟩ := original_critical_eisenstein_graph_and_coefficients_extend Γ C hG hArea
      E hE j hT hYT hY hDeep F (fun i z => (hF i z).1) (fun z l => B z l j) (fun l => hB l j)
      (fun z => P z j) (hP j) (hPGraph j) (fun z => hZero z j) (fun z => hForce z j) (hRight j) s hs
    exact original_scattering_height_one_analytic_of_graph Γ C hG hE i j hT (hCut i)
      (fun z l => B z l j) (fun z => P z j) s (hPGraph j s) W hW hWg (L i j) (hL i j)
      (hLg i j s) (ℓ j) (hℓ j) (hℓg j)
  have hSymGerm (s : ℂ) (i j : Fin C.count) :
      (fun z => B z i j) =ᶠ[𝓝[≠] s] (fun z => B z j i) := by
    let a : ℂ := 1+Complex.I
    let ρ := min (r i j) (r j i)
    have hρ : 0 < ρ := lt_min (hr i j) (hr j i)
    let b := a + (ρ/2 : ℝ)
    have hbR : 1 < b.re := by
      have haR : a.re = 1 := by simp [a,Complex.add_re]
      dsimp only [b]
      rw [Complex.add_re,haR,Complex.ofReal_re]
      linarith
    have hb : b ∈ ball a ρ := by
      rw [mem_ball,dist_eq_norm]
      change ‖a + (ρ/2 : ℝ) - a‖ < ρ
      rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hρ)]
      exact half_lt_self hρ
    have hBN : ∀ᶠ z in 𝓝 b, z ∈ ball a ρ := isOpen_ball.mem_nhds hb
    have hRN : ∀ᶠ z in 𝓝 b, 1 < z.re := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hbR
    have hB' : ∀ᶠ z in 𝓝[≠] b, z ∈ ball a ρ ∧ 1 < z.re := nhdsWithin_le_nhds (hBN.and hRN)
    let D (z : ℂ) := B z i j - B z j i
    have hD : MeromorphicOn D univ := fun z _ => (hB i j z).fun_sub (hB j i z)
    have hTop : meromorphicOrderAt D b = ⊤ := meromorphicOrderAt_eq_top_iff.mpr <| by
      filter_upwards [hB'] with z hz
      have h₁ := hLocal i j z (ball_subset_ball (min_le_left _ _) hz.1) hz.2
      have h₂ := hLocal j i z (ball_subset_ball (min_le_right _ _) hz.1) hz.2
      exact sub_eq_zero.mpr (h₁.symm.trans ((original_initial_scattering_symmetric Γ C i j E hE z hz.2).trans h₂))
    exact (meromorphicOrderAt_eq_top_iff.mp
      (hD.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
        (mem_univ b) (mem_univ s) hTop)).mono fun z hz => sub_eq_zero.mp hz
  have hSym (s : ℂ) (hs : s.re = 1/2) (i j : Fin C.count) : Φ s i j = Φ s j i := by
    have hEq := ((hReadCritical s hs i j).2.trans (hSymGerm s i j)).trans (hReadCritical s hs j i).2.symm
    exact tendsto_nhds_unique (f := fun z => Φ z i j)
      (hReadCritical s hs i j).1.continuousAt.continuousWithinAt
      ((hReadCritical s hs j i).1.continuousAt.continuousWithinAt.congr' hEq.symm)
  have hMat (s : ℂ) (hs : s.re = 1/2) : Φ =ᶠ[𝓝[≠] s] B := by
    have h := eventually_all.mpr fun i => eventually_all.mpr fun j => (hReadCritical s hs i j).2
    exact h.mono fun z hz => Matrix.ext (hz · ·)
  have hCont (s : ℂ) (hs : s.re = 1/2) : ContinuousAt Φ s := by
    apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    exact (hReadCritical s hs i j).1.continuousAt
  have hProd (s : ℂ) (hs : s.re = 1/2) : Φ s * Φ (1-s) = 1 := by
    have hs' : (1-s).re = 1/2 := by simp [Complex.sub_re,hs]; norm_num
    let H := Homeomorph.subLeft (1 : ℂ)
    have hRef : (fun z => Φ (1-z)) =ᶠ[𝓝[≠] s] (fun z => B (1-z)) := by
      have h : ∀ᶠ z in 𝓝[≠] (1-s), Φ z = B z := hMat (1-s) hs'
      rw [←show map H (𝓝[≠] s) = 𝓝[≠] (1-s) from H.map_punctured_nhds_eq s,eventually_map] at h
      exact h
    have hId := original_scattering_coefficients_mul_reflected_eventually Γ C hG hArea
      hT hYT hY hDeep F (fun i z => (hF i z).2) B hB P hGraph hZero hForce s
    have hEg : (fun z => Φ z * Φ (1-z)) =ᶠ[𝓝[≠] s] 1 := by
      filter_upwards [hMat s hs,hRef,hId] with z hz hr hi
      rwa [hz,hr]
    have hC₀ : ContinuousAt (fun z : ℂ => 1-z) s := continuousAt_const.sub continuousAt_id
    have hC : ContinuousAt (fun z => Φ z * Φ (1-z)) s := (hCont s hs).mul ((hCont (1-s) hs').comp hC₀)
    exact tendsto_nhds_unique hC.continuousWithinAt (tendsto_const_nhds.congr' hEg.symm)
  constructor
  · intro t
    let s : ℂ := 1/2 + (t : ℂ) * Complex.I
    have hs : s.re = 1/2 := by norm_num [s,Complex.add_re,Complex.mul_re,Complex.div_re]
    refine ⟨fun i j => (hReadCritical s hs i j).1, Matrix.mem_unitaryGroup_iff.mpr ?_⟩
    have hs' : 1-s = conj s := by
      apply Complex.ext <;> norm_num [Complex.sub_re,Complex.sub_im,hs]
    have hStar : star (Φ s) = Φ (1-s) := by
      ext i j
      change conj (Φ s j i) = Φ (1-s) i j
      rw [hSym s hs j i,hs']
      have h := original_scattering_critical_conj Γ C hG E hE hArea (conj s)
        ((Complex.conj_re s).trans hs) i j
      rw [Complex.conj_conj] at h
      exact h
    change Φ s * star (Φ s) = 1
    rw [hStar]
    exact hProd s hs
  · have hs : (1/2 : ℂ).re = 1/2 := by norm_num [Complex.div_re]
    simpa only [show 1-(1/2 : ℂ) = 1/2 by ring] using hProd (1/2) hs

#print axioms actual_critical_scattering_positive

end WP.V5.Stage1.RegularizedHeat.CriticalScatteringClassical
