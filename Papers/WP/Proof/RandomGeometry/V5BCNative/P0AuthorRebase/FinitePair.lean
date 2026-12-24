import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.FiniteBorel

/-! Expand both finite measures into the original branch cells. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

theorem sector_coords {θ : ℝ} {z : Angle} (hz : z ∈ sector θ (Real.pi / 2)) :
    z.1 ∈ Ico 0 (Real.pi / 2) ∧ z.2 ∈ Ico 0 (Real.pi / 2) := by
  rcases hz with ⟨ha,hb,_,hl⟩
  exact ⟨⟨ha.le,by linarith⟩,⟨hb.le,by linarith⟩⟩

theorem expand_pair {θ : ℝ} {z : Angle} (hz : z ∈ sector θ (Real.pi / 2))
    (A : FiniteTree → ℝ≥0∞) (hA : Measurable A) :
    (∫⁻ a, ∫⁻ b, A (joinTrees z a b) ∂finiteLaw z.2 ∂finiteLaw z.1) =
    ∑' p : Shape × Shape,
      unitTerm z.1 p.1 (fun a => unitTerm z.2 p.2 (fun b => A (joinTrees z a b))) := by
  have ha := (sector_coords hz).1
  have hb := (sector_coords hz).2
  have he : Measurable (fun p : FiniteTree × FiniteTree => A (joinTrees z p.1 p.2)) :=
    hA.comp (measurable_joinTrees.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have : SFinite (finiteLaw z.2) := by unfold finiteLaw; infer_instance
  rw [integrate_finiteLaw (θ := z.1) ⟨ha.1,by linarith [ha.2,Real.pi_pos]⟩ _
    (he.lintegral_prod_right' (ν := finiteLaw z.2)), ENNReal.tsum_prod']
  apply tsum_congr
  intro l
  have hh (a : FiniteTree) := integrate_finiteLaw (θ := z.2)
    ⟨hb.1,by linarith [hb.2,Real.pi_pos]⟩ (fun b => A (joinTrees z a b))
      (he.comp (measurable_const.prodMk measurable_id))
  simp_rw [hh]
  unfold unitTerm
  rw [ENNReal.tsum_mul_left]
  congr 1
  apply lintegral_tsum (f := fun r x => unitTerm z.2 r (fun b => A (joinTrees z ⟨l,x⟩ b)))
  intro r
  apply Measurable.aemeasurable
  exact measurable_unitTerm (θ := fun _ => z.2) measurable_const r
    (fun x b => A (joinTrees z ⟨l,x⟩ b))
    (he.comp (((WP.V5.BC.measurable_sigma_inclusion l).comp measurable_fst).prodMk measurable_snd))

end WP.V5.Brownian.BC.P0AuthorRebase
