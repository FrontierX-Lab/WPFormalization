import Papers.WP.Proof.Spectral.Huang.ActualPairCut.Observable
import Papers.WP.Proof.Local.ActualOrbitalChildProduct.Product

/-! ONE actual all-repetition component family before ALL tests and ordered
pair caps, with genuine full-Aut joint observable. No statistical property
of this family is assumed; the existing actual family producer supplies it. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
open scoped Classical
namespace WP.V5.AHPairCut
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.CutOrbital
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut

/-- Source-facing actual joint Psi. No measurable/invariant AH assumption or
result field occurs: the component source family and all properties are
constructed. Full rooting/recording and statistics remain separate goals. -/
theorem exists_actual_invariant_pair_orbital
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) :
    ∃F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ,
      (∀c,
        (¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0) ∧
        (∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →Measurable (F c f T)) ∧
        ((∃i,i∉zeroSlots D c) →
          (∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
            ∃(p:MarkedCarrierPoint W0)(C:PSL2),
              t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
                (markedImage p.representation).val.group) ∧
          ∀(f:ℝ→ℝ)(T:ℝ)
            (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
            (p:MarkedCarrierPoint W0)(C:PSL2),
            t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
              (markedImage p.representation).val.group →
            F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)) ∧
      ∀(Mcap:ℕ)(f q:ℝ→ℝ)(T S B C:ℝ),HuangTest f T B →HuangTest q S C →
        Measurable (pairCutOrbitalSum W0 Slices D st F Mcap f q T S) ∧
        Measurable (fun t=>ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S t)) ∧
        InvariantObservable W0 Slices D st
          (fun t=>ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S t)) ∧
        ((∀x,0≤f x) →(∀x,0≤q x) →∀t,
          0≤pairCutOrbitalSum W0 Slices D st F Mcap f q T S t) := by
  obtain ⟨F,hF⟩:=exists_cut_component_orbitals W0 Slices M N D st
  refine ⟨F,hF,?_⟩
  intro Mcap f q T S B C hf hq
  have hm:Measurable (pairCutOrbitalSum W0 Slices D st F Mcap f q T S):=
    pairCutOrbitalSum_measurable W0 Slices D st F Mcap f q T S
      (fun c=>(hF c).2.1 f T B hf) (fun c=>(hF c).2.1 q S C hq)
  refine ⟨hm,hm.ennreal_ofReal,?_,?_⟩
  · intro t u htu
    exact congrArg ENNReal.ofReal (pairCutOrbitalSum_relabel W0 Slices D st M F
      (fun c=>(hF c).1) (fun c hp=>((hF c).2.2 hp).1)
      (fun c hp=>((hF c).2.2 hp).2) Mcap f q T S t u htu)
  · intro hfn hqn t
    unfold pairCutOrbitalSum
    apply Finset.sum_nonneg
    intro roots _hroots
    split_ifs
    · apply mul_nonneg
      · exact WP.V5.OrbitalChildProduct.component_nonnegative_of_actual_values W0 Slices M D st F
          (fun c=>(hF c).1) (fun c hp=>((hF c).2.2 hp).1)
          (fun c hp=>((hF c).2.2 hp).2) f T hfn (roots 0) _
      · exact WP.V5.OrbitalChildProduct.component_nonnegative_of_actual_values W0 Slices M D st F
          (fun c=>(hF c).1) (fun c hp=>((hF c).2.2 hp).1)
          (fun c hp=>((hF c).2.2 hp).2) q S hqn (roots 1) _
    · exact le_refl 0

end WP.V5.AHPairCut
