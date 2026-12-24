import Papers.WP.Proof.Local.StarOrbitalCutLaw.Observable

/-! ONE actual allIncident-root AH observable is produced on SAME cut-moduli,
with joint Borel and FULL descriptor-Aut invariance. This is the positive part
of the signed eligible-root sum, not a silently chosen root statistic. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
open scoped Classical
namespace WP.V5.StarOrbitalCut
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.CutOrbital
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut

/-- Source-facing actual joint Psi. No measurable/invariant AH assumption or
result field occurs: the component source family and all properties are
constructed. Full rooting/recording and statistics remain separate goals. -/
theorem exists_actual_invariant_star_orbital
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
      ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
        Measurable (starCutOrbitalSum W0 Slices D st F f T) ∧
        Measurable (fun t=>ENNReal.ofReal (starCutOrbitalSum W0 Slices D st F f T t)) ∧
        InvariantObservable W0 Slices D st
          (fun t=>ENNReal.ofReal (starCutOrbitalSum W0 Slices D st F f T t)) ∧
        ((∀x,0≤f x) →∀t,0 ≤ starCutOrbitalSum W0 Slices D st F f T t) := by
  obtain ⟨F,hF⟩:=exists_cut_component_orbitals W0 Slices M N D st
  refine ⟨F,hF,?_⟩
  intro f T B hf
  have hm:Measurable (starCutOrbitalSum W0 Slices D st F f T):=
    starCutOrbitalSum_measurable W0 Slices D st F f T (fun c=>(hF c).2.1 f T B hf)
  refine ⟨hm,hm.ennreal_ofReal,?_,?_⟩
  · intro t u htu
    exact congrArg ENNReal.ofReal (starCutOrbitalSum_relabel W0 Slices D st M F
      (fun c=>(hF c).1) (fun c hp=>((hF c).2.2 hp).1)
      (fun c hp=>((hF c).2.2 hp).2) f T t u htu)
  · intro hNonneg t
    unfold starCutOrbitalSum
    apply Finset.sum_nonneg
    intro c _
    by_cases hp:∃i,i∉zeroSlots D c
    · refine Quot.inductionOn ((cutModuliToTotal W0 Slices D st t).2 c) (fun tr=>?_) 
      obtain ⟨p,C,hC⟩:=((hF c).2.2 hp).1 tr
      rw [((hF c).2.2 hp).2 f T tr p C hC]
      exact intrinsic_orbital_nonneg (p.surface Slices M) f T hNonneg
    · rw [(hF c).1 hp]

end WP.V5.StarOrbitalCut
