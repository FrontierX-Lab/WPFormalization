import Papers.WP.Proof.Local.StarOrbitalCutLaw.Graph
import Papers.WP.Proof.Spectral.Huang.CutOrbital.Source

/-! The actual AH observable sums over ALL legitimate allIncident roots,
with the original source family and existing cut-moduli sigma. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical
namespace WP.V5.StarOrbitalCut
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut WP.V5.CutOrbital
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
  (Slices:ClassicalBorderedSlices W0) {n r:ℕ} (D:MulticurveCutData n r)
  (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
/-- Sum over EVERY genuine all-edge-incident candidate root. The source
family zeros exactly no-positive-slot components; no chosen Fin root is fixed. -/
def starCutOrbitalSum (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (f:ℝ→ℝ) (T:ℝ) (t:CutModuli (W0:=W0) (D:=D) Slices st) : ℝ :=
  ∑c∈Finset.univ.filter (fun c=>∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c),F c f T ((cutModuliToTotal W0 Slices D st t).2 c)

/-- True joint measurability on the EXISTING cut-moduli sigma, not a new
sigma defined from the desired observable or a measurable cut selector. -/
theorem starCutOrbitalSum_measurable
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (f:ℝ→ℝ) (T:ℝ) (hF:∀c,Measurable (F c f T)) :
    Measurable (starCutOrbitalSum W0 Slices D st F f T) := by
  have hm:Measurable (cutModuliToTotal W0 Slices D st):=comap_measurable _
  exact Finset.measurable_sum _ (fun c _=>
    (hF c).comp ((measurable_pi_apply c).comp (measurable_snd.comp hm)))


/-- The same physical filling observable restricted to specified carrier types. -/
def starCutOrbitalSumSelected (select : Fin D.components → Prop)
    (F : ∀ c : Fin D.components, (ℝ → ℝ) → ℝ → PieceTotal W0 D st c → ℝ)
    (f : ℝ → ℝ) (T : ℝ) (t : CutModuli (W0 := W0) (D := D) Slices st) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => (∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e, b) = c) ∧
    select c), F c f T ((cutModuliToTotal W0 Slices D st t).2 c)

theorem starCutOrbitalSum_selected_measurable (select : Fin D.components → Prop)
    (F : ∀ c : Fin D.components, (ℝ → ℝ) → ℝ → PieceTotal W0 D st c → ℝ)
    (f : ℝ → ℝ) (T : ℝ) (hF : ∀ c, Measurable (F c f T)) :
    Measurable (starCutOrbitalSumSelected W0 Slices D st select F f T) := by
  have hm : Measurable (cutModuliToTotal W0 Slices D st) := comap_measurable _
  exact Finset.measurable_sum _ (fun c _ =>
    (hF c).comp ((measurable_pi_apply c).comp (measurable_snd.comp hm)))

/-- The physical scalar is invariant under a cut relabelling preserving
the selected carrier types. -/
theorem starCutOrbitalSum_selected_relabel
    (M:HuangBorderedModuliFamily.{u,v,w} G)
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
    (select : Fin D.components → Prop)
    (hSelect : ∀ (a : D.Isomorphism D) c, select c ↔ select (a.vertexEquiv c))
    (f:ℝ→ℝ) (T:ℝ) (t u:CutModuli (W0:=W0) (D:=D) Slices st)
    (htu:PhysicalRelabel W0 Slices D st t u) :
    starCutOrbitalSumSelected W0 Slices D st select F f T t =
      starCutOrbitalSumSelected W0 Slices D st select F f T u := by
  obtain ⟨_hLengths, a, hGroups⟩ := htu
  unfold starCutOrbitalSumSelected
  apply Finset.sum_equiv a.vertexEquiv
  · intro c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr (allIncident_relabel a c) (hSelect a c)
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

/-- Actual full-Aut star-root scalar invariance from literal original-group values.
The component properties are intermediate outputs of the OWN source family. -/
theorem starCutOrbitalSum_relabel
    (M:HuangBorderedModuliFamily.{u,v,w} G)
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
    starCutOrbitalSum W0 Slices D st F f T t=starCutOrbitalSum W0 Slices D st F f T u := by
  simpa only [starCutOrbitalSumSelected, starCutOrbitalSum, and_true] using
    starCutOrbitalSum_selected_relabel W0 Slices D st M F hZero hPoint hValue
      (fun _ => True) (fun _ _ => Iff.rfl) f T t u htu

end WP.V5.StarOrbitalCut
