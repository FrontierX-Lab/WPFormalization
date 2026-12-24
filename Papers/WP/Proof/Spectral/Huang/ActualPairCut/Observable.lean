import Papers.WP.Proof.Local.StarOrbitalCutLaw.Source
import Papers.WP.Proof.Local.DisjointPairTemplate.SourceOrbit

/-! Actual all-repetition AH on ALL ordered distinct cut roots. The full
descriptor is retained, including shared seams and both germs of loops.
No root selector, tuple fibre or statistical field is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical BigOperators
namespace WP.V5.AHPairCut
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut WP.V5.CutOrbital
open WP.V5.Stage1
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) {n r:ℕ} (D:MulticurveCutData n r)
  (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- The literal ordered two-child AH product, with the original full edge
cover and individual genus/cusp/half-side caps. There is no exchange factor. -/
def pairCutOrbitalSum
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (M:ℕ) (f q:ℝ→ℝ) (T S:ℝ)
    (t:CutModuli (W0:=W0) (D:=D) Slices st):ℝ:=
  ∑roots:Fin 2→Fin D.components,if PairCutCover.Eligible D M roots then
    F (roots 0) f T ((cutModuliToTotal W0 Slices D st t).2 (roots 0))*
      F (roots 1) q S ((cutModuliToTotal W0 Slices D st t).2 (roots 1)) else 0

theorem pairCutOrbitalSum_measurable
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (M:ℕ) (f q:ℝ→ℝ) (T S:ℝ)
    (hf:∀c,Measurable (F c f T)) (hq:∀c,Measurable (F c q S)):
    Measurable (pairCutOrbitalSum W0 Slices D st F M f q T S):=by
  have hm:Measurable (cutModuliToTotal W0 Slices D st):=comap_measurable _
  apply Finset.measurable_sum
  intro roots _hroots
  by_cases he:PairCutCover.Eligible D M roots
  · simp only [he,ite_true]
    exact ((hf (roots 0)).comp ((measurable_pi_apply (roots 0)).comp
      (measurable_snd.comp hm))).mul
      ((hq (roots 1)).comp ((measurable_pi_apply (roots 1)).comp (measurable_snd.comp hm)))
  · simp only [he,ite_false]
    exact measurable_const

/-- Actual same-group values transport BOTH roots with ONE complete
descriptor automorphism. Summing all ordered roots supplies full-Aut
invariance, without falsely fixing an arbitrary component. -/
theorem pairCutOrbitalSum_relabel
    (M0:HuangBorderedModuliFamily.{u,v,w} G)
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (hZero:∀c,¬(∃i,i∉zeroSlots D c) →∀f T z,F c f T z=0)
    (hPoint:∀c,(∃i,i∉zeroSlots D c) →
      ∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
        ∃(p:MarkedCarrierPoint W0)(C:PSL2),
          t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
            (markedImage p.representation).val.group)
    (hValue:∀c,(∃i,i∉zeroSlots D c) →
      ∀(f:ℝ→ℝ)(T:ℝ)
        (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
        (p:MarkedCarrierPoint W0)(C:PSL2),
        t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
          (markedImage p.representation).val.group →
        F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M0) f T)
    (M:ℕ) (f q:ℝ→ℝ) (T S:ℝ) (t u:CutModuli (W0:=W0) (D:=D) Slices st)
    (htu:PhysicalRelabel W0 Slices D st t u):
    pairCutOrbitalSum W0 Slices D st F M f q T S t=
      pairCutOrbitalSum W0 Slices D st F M f q T S u:=by
  obtain ⟨_hx,a,ha⟩:=htu
  have hComponent (c:Fin D.components) (f0:ℝ→ℝ) (T0:ℝ):
      F c f0 T0 ((cutModuliToTotal W0 Slices D st t).2 c)=
      F (a.vertexEquiv c) f0 T0
        ((cutModuliToTotal W0 Slices D st u).2 (a.vertexEquiv c)):=by
    by_cases hp:∃i,i∉zeroSlots D c
    · have hp':∃i,i∉zeroSlots D (a.vertexEquiv c):=(positive_slot_relabel a c).mp hp
      obtain ⟨rho,tau,C,hr,ht,hC,_hPeripheral⟩:=ha c
      let tr:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c):=
        ⟨(cutLengthFace D t.1 c,rho.val),rho.property⟩
      let tu:TotalRepresentation (pieceReference W0 D st (a.vertexEquiv c))
          (zeroSlots D (a.vertexEquiv c)):=
        ⟨(cutLengthFace D u.1 (a.vertexEquiv c),tau.val),tau.property⟩
      obtain ⟨p,B,hB⟩:=hPoint (a.vertexEquiv c) hp' tu
      have hid:tr.val.2.hom.range.map (MulAut.conj (1:PSL2)).toMonoidHom=tr.val.2.hom.range:=by
        ext z
        constructor
        · intro hz
          obtain ⟨x,hx,hxz⟩:=Subgroup.mem_map.mp hz
          have he:x=z:=by change (1:PSL2)*x*1⁻¹=z at hxz;simpa using hxz
          exact he ▸ hx
        · intro hz
          exact Subgroup.mem_map.mpr ⟨z,hz,by change (1:PSL2)*z*1⁻¹=z;simp⟩
      have hRaw:tr.val.2.hom.range.map (MulAut.conj C).toMonoidHom=tu.val.2.hom.range:=hC
      have hP:=AllFaceOrbital.conjugacy_transfer 1 B C hid hB hRaw
      rw [component_total_represented W0 Slices D st t c rho hr,
        component_total_represented W0 Slices D st u (a.vertexEquiv c) tau ht]
      exact (hValue c hp f0 T0 tr p (B*C*1⁻¹) hP).trans
        (hValue (a.vertexEquiv c) hp' f0 T0 tu p B hB).symm
    · have hp':¬(∃i,i∉zeroSlots D (a.vertexEquiv c)):=by
        intro h;exact hp ((positive_slot_relabel a c).mpr h)
      rw [hZero c hp,hZero (a.vertexEquiv c) hp']
  have he (roots:Fin 2→Fin D.components):PairCutCover.Eligible D M roots ↔
      PairCutCover.Eligible D M (fun i=>a.vertexEquiv (roots i)):=by
    constructor
    · exact DisjointTemplate.pair_eligible_transport a roots
    · intro h
      have hh:=DisjointTemplate.pair_eligible_transport a.symm (fun i=>a.vertexEquiv (roots i)) h
      change PairCutCover.Eligible D M (fun i=>a.vertexEquiv.symm (a.vertexEquiv (roots i))) at hh
      simpa only [Equiv.symm_apply_apply] using hh
  let e:(Fin 2→Fin D.components)≃(Fin 2→Fin D.components):=
    Equiv.piCongrRight (fun _=>a.vertexEquiv)
  unfold pairCutOrbitalSum
  apply Fintype.sum_equiv e
  intro roots
  change (if PairCutCover.Eligible D M roots then _ else 0)=
    if PairCutCover.Eligible D M (fun i=>a.vertexEquiv (roots i)) then _ else 0
  by_cases hroot:PairCutCover.Eligible D M roots
  · rw [ite_eq_left hroot,ite_eq_left ((he roots).mp hroot)]
    exact congrArg₂ (fun x y:ℝ=>x*y) (hComponent (roots 0) f T) (hComponent (roots 1) q S)
  · rw [ite_eq_right hroot,ite_eq_right (fun hh=>hroot ((he roots).mpr hh))]

end WP.V5.AHPairCut
