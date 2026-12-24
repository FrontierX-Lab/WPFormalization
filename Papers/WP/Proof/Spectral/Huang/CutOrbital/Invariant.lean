import Papers.WP.Proof.Spectral.Huang.CutOrbital.Measurable
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Full descriptor-Aut invariance of the sum over positive-boundary
components. No arbitrary selected component/root is assumed fixed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical
namespace WP.V5.CutOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut

lemma positive_slot_iff_halfside {n r:ℕ} (D:MulticurveCutData n r) (c:Fin D.components) :
    (∃i,i∉zeroSlots D c) ↔ ∃e:Fin r×Fin 2,D.edgeVertex e=c := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨b,rfl⟩:=(Fintype.equivFin (D.Boundary c)).surjective i
    cases b with
    | inl j => exact (hi ⟨j,by simp⟩).elim
    | inr e => exact ⟨e.val,e.property⟩
  · rintro ⟨e,he⟩
    refine ⟨Fintype.equivFin _ (Sum.inr (⟨e,he⟩:{e:Fin r×Fin 2 //D.edgeVertex e=c})),?_⟩
    rintro ⟨j,hj⟩
    have heq:(Sum.inr (⟨e,he⟩:{e:Fin r×Fin 2 //D.edgeVertex e=c}):D.Boundary c)=Sum.inl j:=by
      simpa only [Equiv.symm_apply_apply] using hj
    cases heq

lemma halfside_transport {n r:ℕ} {D E:MulticurveCutData n r}
    (a:D.Isomorphism E) (c:Fin D.components)
    (hc:∃e:Fin r×Fin 2,D.edgeVertex e=c) :
    ∃e:Fin r×Fin 2,E.edgeVertex e=a.vertexEquiv c := by
  obtain ⟨⟨e,s⟩,he⟩:=hc
  exact ⟨(e,if a.flip e then s.rev else s),
    (a.edge_eq e s).symm.trans (congrArg a.vertexEquiv he)⟩

lemma positive_slot_relabel {n r:ℕ} {D:MulticurveCutData n r}
    (a:D.Isomorphism D) (c:Fin D.components) :
    (∃i,i∉zeroSlots D c) ↔ ∃i,i∉zeroSlots D (a.vertexEquiv c) := by
  rw [positive_slot_iff_halfside,positive_slot_iff_halfside]
  constructor
  · exact halfside_transport a c
  · intro hp
    have hb:=halfside_transport a.symm (a.vertexEquiv c) hp
    simpa only [MulticurveCutData.Isomorphism.symm,Equiv.symm_apply_apply] using hb

variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  {n r:ℕ} (D:MulticurveCutData n r)
  (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- Actual full-Aut scalar invariance from literal original-group values.
The component properties are intermediate outputs of the OWN source family. -/
theorem cutOrbitalSum_relabel
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (hZero:∀c,¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0)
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
        F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)
    (f:ℝ→ℝ) (T:ℝ) (t u:CutModuli (W0:=W0) (D:=D) Slices st)
    (htu:PhysicalRelabel W0 Slices D st t u) :
    cutOrbitalSum W0 Slices D st F f T t=cutOrbitalSum W0 Slices D st F f T u := by
  obtain ⟨_hLengths,a,hGroups⟩:=htu
  unfold cutOrbitalSum
  apply Finset.sum_equiv a.vertexEquiv
  · intro c; simp
  · intro c _
    by_cases hp:∃i,i∉zeroSlots D c
    · have hp':∃i,i∉zeroSlots D (a.vertexEquiv c):=(positive_slot_relabel a c).mp hp
      obtain ⟨rho,tau,C,hr,ht,hC,_hPeripheral⟩:=hGroups c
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
      exact (hValue c hp f T tr p (B*C*1⁻¹) hP).trans
        (hValue (a.vertexEquiv c) hp' f T tu p B hB).symm
    · have hp':¬(∃i,i∉zeroSlots D (a.vertexEquiv c)):=by
        intro h;exact hp ((positive_slot_relabel a c).mpr h)
      rw [hZero c hp,hZero (a.vertexEquiv c) hp']

end WP.V5.CutOrbital
