import Papers.WP.Proof.Spectral.Funnel.PairNormalization.TwoParabolicNormalization
import Papers.WP.Proof.Spectral.Hecke.Definitions

/-! A genuine supplied cusp frame is composed into ONE simultaneous pair
and generated-group conjugator. No native F_s conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ParabolicPairProof
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel.Axial
open scoped MatrixGroups

/-- Frames and traces concern literal matrices and are normal geometric data;
the simultaneous source-pair normalization is a proved conclusion. -/
theorem normalize_framed_pair (X Y P : SL(2,ℝ)) (a w : ℝ) (ha : 0 < a) (hw : 0 < w)
    (hX : P*X*P⁻¹=parabolicA a) (hY : Matrix.trace Y.val=2)
    (hXY : Matrix.trace (X*Y).val=2-w^2) :
    ∃ C : SL(2,ℝ), C*X*C⁻¹=parabolicA w ∧ C*Y*C⁻¹=parabolicB w := by
  let Z:=P*Y*P⁻¹
  have hZ : Matrix.trace Z.val=2 := (trace_conjugate Y P).trans hY
  have hAZ : Matrix.trace (parabolicA a*Z).val=2-w^2 := by
    rw [←hX]
    have he : (P*X*P⁻¹)*Z=P*(X*Y)*P⁻¹ := by dsimp only [Z]; group
    rw [he]
    exact (trace_conjugate (X*Y) P).trans hXY
  obtain ⟨C,hC1,hC2⟩:=normalize_two_parabolics a w ha hw Z hZ hAZ
  refine ⟨C*P,?_,?_⟩
  · calc
      (C*P)*X*(C*P)⁻¹=C*(P*X*P⁻¹)*C⁻¹ := by group
      _=parabolicA w := by rw [hX]; exact hC1
  · calc
      (C*P)*Y*(C*P)⁻¹=C*Z*C⁻¹ := by dsimp only [Z]; group
      _=parabolicB w := hC2

lemma generated_group_conjugacy (X Y C : SL(2,ℝ)) (w : ℝ)
    (hX : C*X*C⁻¹=parabolicA w) (hY : C*Y*C⁻¹=parabolicB w) :
    (Subgroup.closure {X,Y}).map (MulAut.conj C).toMonoidHom=twoParabolicSLGroup w := by
  rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
  change Subgroup.closure {C*X*C⁻¹,C*Y*C⁻¹}=Subgroup.closure {parabolicA w,parabolicB w}
  rw [hX,hY]

/-- Full actual two-generator subgroup conjugacy, not only cyclic trace or
length equality. The physical model/marked-source application remains separate. -/
theorem normalized_framed_group (X Y P : SL(2,ℝ)) (a w : ℝ) (ha : 0 < a) (hw : 0 < w)
    (hX : P*X*P⁻¹=parabolicA a) (hY : Matrix.trace Y.val=2)
    (hXY : Matrix.trace (X*Y).val=2-w^2) :
    ∃ C : SL(2,ℝ), (C*X*C⁻¹=parabolicA w) ∧ (C*Y*C⁻¹=parabolicB w) ∧
      (Subgroup.closure {X,Y}).map (MulAut.conj C).toMonoidHom=twoParabolicSLGroup w := by
  obtain ⟨C,h1,h2⟩:=normalize_framed_pair X Y P a w ha hw hX hY hXY
  exact ⟨C,h1,h2,generated_group_conjugacy X Y C w h1 h2⟩

end WP.V5.Spectral.ParabolicPairProof
