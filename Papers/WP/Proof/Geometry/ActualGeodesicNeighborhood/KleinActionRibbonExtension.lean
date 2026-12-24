import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinRibbonRailTransport

/-! A genuine Klein deck transition can be extended continuously off a
compact edge chart while retaining its exact values and derivatives
on a whole neighborhood of that chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

/-- The denominator of an actual projective change has a positive
uniform lower bound near any compact subset of the open Klein disk. -/
theorem exists_continuous_klein_action_along_compact
    (g : GL (Fin 2) ℝ) (K : Set ℂ) (hK : IsCompact K)
    (hDisk : K ⊆ ball (0 : ℂ) 1) :
    ∃ (F : C(ℂ, ℂ)) (U : Set ℂ), IsOpen U ∧ K ⊆ U ∧ EqOn F (kleinAction g) U := by
  have hDen : Continuous (kleinActionDenom g) := by
    unfold kleinActionDenom
    simp only [←Complex.reCLM_apply,←Complex.imCLM_apply]
    fun_prop
  have hNum : Continuous (kleinActionNumer g) := by
    have hh : Continuous (fun w : ℂ => (((kleinActionNumer g w).re : ℝ) : ℂ) +
        (((kleinActionNumer g w).im : ℝ) : ℂ) * Complex.I) := by
      dsimp only [kleinActionNumer]
      simp only [←Complex.reCLM_apply,←Complex.imCLM_apply,←Complex.ofRealCLM_apply]
      fun_prop
    exact hh.congr (fun w => Complex.re_add_im (kleinActionNumer g w))
  by_cases hEmpty : K.Nonempty
  · obtain ⟨p,hp,hMin⟩ := hK.exists_isMinOn hEmpty hDen.continuousOn
    let ε := kleinActionDenom g p / 2
    have hpDisk := hDisk hp
    have hpNorm : ‖p‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using hpDisk
    have hpPos := kleinActionDenom_pos g p hpNorm
    have hε : 0 < ε := half_pos hpPos
    let D (z : ℂ) := max ε (kleinActionDenom g z)
    have hD : Continuous D := continuous_const.max hDen
    have hDZ (z : ℂ) : D z ≠ 0 := (hε.trans_le (le_max_left _ _)).ne'
    let F : C(ℂ, ℂ) := ⟨fun z => (D z)⁻¹ • kleinActionNumer g z,(hD.inv₀ hDZ).smul hNum⟩
    let U := kleinActionDenom g ⁻¹' Ioi ε
    refine ⟨F,U,isOpen_Ioi.preimage hDen,?_,?_⟩
    · intro x hx
      exact (half_lt_self hpPos).trans_le (hMin hx)
    · intro z hz
      have hz' : ε < kleinActionDenom g z := hz
      have h := hz'.le
      change (max ε (kleinActionDenom g z))⁻¹ • kleinActionNumer g z = _
      rw [max_eq_right h]
      rfl
  · exact ⟨ContinuousMap.const ℂ 0,∅,isOpen_empty, fun x hx => False.elim (hEmpty ⟨x,hx⟩),fun _ h => False.elim h⟩

end WP.V5.Stage1.GeodesicNeighborhood
