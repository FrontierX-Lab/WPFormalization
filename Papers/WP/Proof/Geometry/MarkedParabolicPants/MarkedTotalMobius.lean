import Papers.WP.Proof.Geometry.MarkedParabolicPants.SmoothMarkedMatrixAction
import Papers.WP.Proof.Geometry.MarkedParabolicPants.MarkedSmoothInverseCharts

/-! The original parameterwise Möbius coordinate changes are smooth and
have invertible real total derivative on the genuine domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

def markedTotalMobius (M : ℝ → SL(2,ℝ)) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1,mobiusExpression (M p.1) p.2)

theorem markedTotalMobius_mapsTo (M : ℝ → SL(2,ℝ)) (I : Set ℝ) :
    MapsTo (markedTotalMobius M) (I ×ˢ {z : ℂ | 0 < z.im}) (I ×ˢ {z : ℂ | 0 < z.im}) := by
  intro p hp
  exact ⟨hp.1,mobiusExpression_im_pos (M p.1) hp.2⟩

theorem markedTotalMobius_inverse_apply (M : ℝ → SL(2,ℝ)) (p : ℝ × ℂ) (hp : 0 < p.2.im) :
    markedTotalMobius (fun t => (M t)⁻¹) (markedTotalMobius M p) = p := by
  let z : ℍ := ⟨p.2,hp⟩
  apply Prod.ext
  · rfl
  · change mobiusExpression (M p.1)⁻¹ (mobiusExpression (M p.1) z) = (z : ℂ)
    rw [mobiusExpression_on_upper (M p.1) z,
      mobiusExpression_on_upper (M p.1)⁻¹ ((M p.1) • z),inv_smul_smul]

theorem markedTotalMobius_smooth {M : ℝ → SL(2,ℝ)} {I : Set ℝ}
    (hM : SmoothMatrixEntries I M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (markedTotalMobius M) (I ×ˢ {z : ℂ | 0 < z.im}) := by
  let D := I ×ˢ {z : ℂ | 0 < z.im}
  have hCoord (i j : Fin 2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => M p.1 i j) D :=
    (hM i j).comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  exact contDiff_fst.contDiffOn.prodMk
    (contDiffOn_mobiusExpression hCoord contDiff_snd.contDiffOn (fun _ hp => hp.2))

theorem markedTotalMobius_derivative_isInvertible {M : ℝ → SL(2,ℝ)} {I : Set ℝ}
    (hI : IsOpen I) (hM : SmoothMatrixEntries I M) {p : ℝ × ℂ}
    (hp : p.1 ∈ I) (hz : 0 < p.2.im) : (fderiv ℝ (markedTotalMobius M) p).IsInvertible := by
  let D := I ×ˢ {z : ℂ | 0 < z.im}
  let f := markedTotalMobius M
  let g := markedTotalMobius (fun t => (M t)⁻¹)
  have hD : IsOpen D := hI.prod (isOpen_lt continuous_const Complex.continuous_im)
  have hpD : p ∈ D := ⟨hp,hz⟩
  have hfD : f p ∈ D := markedTotalMobius_mapsTo M I hpD
  have hf : DifferentiableAt ℝ f p :=
    ((markedTotalMobius_smooth hM p hpD).contDiffAt (hD.mem_nhds hpD)).differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ g (f p) :=
    ((markedTotalMobius_smooth hM.inv (f p) hfD).contDiffAt (hD.mem_nhds hfD)).differentiableAt (by norm_num)
  apply fderiv_isInvertible_of_local_inverses hf hg
  · filter_upwards [hD.mem_nhds hpD] with q hq
    exact markedTotalMobius_inverse_apply M q hq.2
  · filter_upwards [hD.mem_nhds hfD] with q hq
    have hh := markedTotalMobius_inverse_apply (fun t => (M t)⁻¹) q hq.2
    have he : (fun t => ((M t)⁻¹)⁻¹) = M := funext fun t => inv_inv (M t)
    rw [he] at hh
    exact hh

#print axioms markedTotalMobius_derivative_isInvertible

end WP.V5.Stage1.MarkedPantsFamilyProposal
