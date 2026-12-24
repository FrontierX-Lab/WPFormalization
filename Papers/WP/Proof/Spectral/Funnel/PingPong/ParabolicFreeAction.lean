import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicCoherentLift

/-! Free action on the actual upper half-plane follows from discreteness,
finite stabilizers and torsion-freeness, all proved above or in Mathlib. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open Set WP.V5.Local WP.V5.Local.Representation
open scoped UpperHalfPlane MatrixGroups

theorem sourceSLGroup_free (w : ℝ) (hw : 2 < w) :
    IsCancelSMul (sourceHom w).range ℍ := by
  let _ := sourceSLGroup_discrete w hw
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro a z ha
  have hfinite := ProperlyDiscontinuousSMul.finite_stabilizer (Γ := (sourceHom w).range) z
  let _ : Finite (MulAction.stabilizer (sourceHom w).range z) := hfinite.to_subtype
  let b : MulAction.stabilizer (sourceHom w).range z := ⟨a,ha⟩
  obtain ⟨m,hm,hpow⟩ := (isOfFinOrder_of_finite b).exists_pow_eq_one
  exact sourceSLGroup_torsionFree w hw a m hm (congrArg Subtype.val hpow)

/-- The effective action is free on the SAME actual half-plane too. -/
theorem sourcePSLGroup_free (w : ℝ) (hw : 2 < w) :
    IsCancelSMul (sourcePSLHom w).range ℍ := by
  let _ := sourceSLGroup_free w hw
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro a z ha
  obtain ⟨x,hx⟩:=a.property
  let b : (sourceHom w).range := ⟨sourceHom w x,⟨x,rfl⟩⟩
  have hb : b • z=z := by
    change sourceHom w x • z=z
    rw [←sourcePSLHom_smul,hx]
    exact ha
  have hb1 : b=1 := IsCancelSMul.eq_one_of_smul hb
  have hx1 : x=1 := sourceHom_injective w hw
    ((congrArg Subtype.val hb1).trans (map_one _).symm)
  apply Subtype.ext
  change (a:PSL2)=1
  simpa only [hx1,map_one] using hx.symm

theorem parabolicCoherentLift_discrete (w : ℝ) (hw : 2 < w) :
    DiscreteTopology (parabolicCoherentLift w hw).group := sourceSLGroup_discrete w hw

theorem parabolicCoherentLift_free (w : ℝ) (hw : 2 < w) :
    IsCancelSMul (parabolicCoherentLift w hw).group ℍ := sourceSLGroup_free w hw

end WP.V5.Spectral.FunnelPingPongProof
