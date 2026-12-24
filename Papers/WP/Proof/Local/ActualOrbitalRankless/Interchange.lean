import Papers.WP.Proof.Local.ActualOrbitalAllocation.Source
import Papers.WP.Proof.Local.ActualOrbitalPhysical.Rank

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.OrbitalRankless
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.CutEdgeReindex WP.V5.Stage1.PairEdges WP.V5.OrbitalExpanded
open WP.V5.SourceLabels WP.V5.RootCuspClass WP.V5.GlobalAllocation
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- All source allocation sums genuinely pass through the SAME physical
NN integral using the actual Borel root weights. No finite-integral
hypothesis or default Bochner value is used. -/
theorem actual_allocation_integral_interchange {n r:ℕ}(g q:ℕ)(W:ℝ)
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    (∫⁻x:PositiveLengths r,
      (∑k:Fin (q+3),(k.val.factorial:ℝ≥0∞)⁻¹*
        ∑h:Fin (q+3),∑a:Fin (q+3),
          if 2*h.val+a.val+k.val≤q+2 then
            ∑p:SlotPattern k.val,∑z:RootCuspAssignments p g h.val a.val (n:=n),
              ∑e:Fin r≃Fin (Fintype.card p.Edge),
                ENNReal.ofReal ((edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
                  rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
                    (allocated_descriptor_stable p g h.val z.val e) (root p) x f T)
          else 0)*∏i,ENNReal.ofReal (x.val i)
      ∂positiveLengthMeasure.restrict (physicalBox r W))=
    ∑k:Fin (q+3),(k.val.factorial:ℝ≥0∞)⁻¹*
      ∑h:Fin (q+3),∑a:Fin (q+3),
        if 2*h.val+a.val+k.val≤q+2 then
          ∑p:SlotPattern k.val,∑z:RootCuspAssignments p g h.val a.val (n:=n),
            ∑e:Fin r≃Fin (Fintype.card p.Edge),
              ∫⁻x:PositiveLengths r,
                ENNReal.ofReal ((edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
                  rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
                    (allocated_descriptor_stable p g h.val z.val e) (root p) x f T)*
                    ∏i,ENNReal.ofReal (x.val i)
                ∂positiveLengthMeasure.restrict (physicalBox r W)
        else 0:=by
  let mu:Measure (PositiveLengths r):=positiveLengthMeasure.restrict (physicalBox r W)
  let J(x:PositiveLengths r):ℝ≥0∞:=∏i,ENNReal.ofReal (x.val i)
  have hJ:Measurable J:=Finset.measurable_prod _
    (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  let V(k h a:Fin (q+3))(p:SlotPattern k.val)
      (z:RootCuspAssignments p g h.val a.val (n:=n))
      (e:Fin r≃Fin (Fintype.card p.Edge))(x:PositiveLengths r):ℝ≥0∞:=
    ENNReal.ofReal ((edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e).volumeProduct G x.val*
      rootAverage M (edgePullback ((skeleton p).cutData z.val.val.1 z.val.val.2) e)
        (allocated_descriptor_stable p g h.val z.val e) (root p) x f T)
  have hV(k h a:Fin (q+3))(p:SlotPattern k.val)
      (z:RootCuspAssignments p g h.val a.val (n:=n))
      (e:Fin r≃Fin (Fintype.card p.Edge)):Measurable (V k h a p z e):=
    (measurable_root_weight W0 Slices M N _
      (allocated_descriptor_stable p g h.val z.val e) (root p) f T B hf).ennreal_ofReal
  let U(k h a:Fin (q+3))(x:PositiveLengths r):ℝ≥0∞:=
    if 2*h.val+a.val+k.val≤q+2 then ∑p:SlotPattern k.val,∑z,∑e,V k h a p z e x else 0
  have hU(k h a:Fin (q+3)):Measurable (U k h a):=by
    by_cases hb:2*h.val+a.val+k.val≤q+2
    · simp only [U,ite_eq_left hb]
      exact Finset.measurable_sum _ (fun p _=>Finset.measurable_sum _ (fun z _=>
        Finset.measurable_sum _ (fun e _=>hV k h a p z e)))
    · simp only [U,ite_eq_right hb];exact measurable_const
  have hs {ι:Type}[Fintype ι](F:ι→PositiveLengths r→ℝ≥0∞)(hm:∀i,Measurable (F i)):
      (∫⁻x,(∑i,F i x)*J x ∂mu)=∑i,∫⁻x,F i x*J x ∂mu:=by
    simp_rw [Finset.sum_mul]
    exact lintegral_finsetSum _ (fun i _=>(hm i).mul hJ)
  have hE(k h a:Fin (q+3))(p:SlotPattern k.val)
      (z:RootCuspAssignments p g h.val a.val (n:=n)):
      Measurable (fun x=>∑e:Fin r≃Fin (Fintype.card p.Edge),V k h a p z e x):=by
    apply Finset.measurable_sum
    intro e _he
    exact hV k h a p z e
  have hP(k h a:Fin (q+3))(p:SlotPattern k.val):
      Measurable (fun x=>∑z:RootCuspAssignments p g h.val a.val (n:=n),
        ∑e:Fin r≃Fin (Fintype.card p.Edge),V k h a p z e x):=by
    apply Finset.measurable_sum
    intro z _hz
    exact hE k h a p z
  have hinner(k h a:Fin (q+3)):
      (∫⁻x,U k h a x*J x ∂mu)=
      if 2*h.val+a.val+k.val≤q+2 then
        ∑p:SlotPattern k.val,∑z,∑e,∫⁻x,V k h a p z e x*J x ∂mu else 0:=by
    by_cases hb:2*h.val+a.val+k.val≤q+2
    · simp only [U,ite_eq_left hb]
      rw [hs (fun (p:SlotPattern k.val) x=>∑z:RootCuspAssignments p g h.val a.val (n:=n),
        ∑e:Fin r≃Fin (Fintype.card p.Edge),V k h a p z e x) (hP k h a)]
      apply Finset.sum_congr rfl
      intro p _hp
      rw [hs (fun (z:RootCuspAssignments p g h.val a.val (n:=n)) x=>
        ∑e:Fin r≃Fin (Fintype.card p.Edge),V k h a p z e x) (hE k h a p)]
      apply Finset.sum_congr rfl
      intro z _hz
      exact hs (V k h a p z) (hV k h a p z)
    · simp [U,hb]
  change (∫⁻x,(∑k:Fin (q+3),(k.val.factorial:ℝ≥0∞)⁻¹*
    ∑h:Fin (q+3),∑a:Fin (q+3),U k h a x)*J x ∂mu)=_
  rw [hs (fun k x=>(k.val.factorial:ℝ≥0∞)⁻¹*∑h:Fin (q+3),∑a:Fin (q+3),U k h a x)
    (fun k=>(Finset.measurable_sum _ (fun h _=>
    Finset.measurable_sum _ (fun a _=>hU k h a))).const_mul _)]
  apply Finset.sum_congr rfl
  intro k _hk
  calc
    _ = ∫⁻x,(k.val.factorial:ℝ≥0∞)⁻¹*((∑h:Fin (q+3),∑a:Fin (q+3),U k h a x)*J x) ∂mu:=by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun x=>mul_assoc _ _ _)
    _ = (k.val.factorial:ℝ≥0∞)⁻¹*(∫⁻x,(∑h:Fin (q+3),∑a:Fin (q+3),U k h a x)*J x ∂mu):=
      lintegral_const_mul _ ((Finset.measurable_sum _ (fun h _=>
        Finset.measurable_sum _ (fun a _=>hU k h a))).mul hJ)
    _ = _ :=by
      congr 1
      rw [hs (fun h x=>∑a:Fin (q+3),U k h a x)
        (fun h=>Finset.measurable_sum _ (fun a _=>hU k h a))]
      apply Finset.sum_congr rfl
      intro h _hh
      rw [hs (U k h) (hU k h)]
      apply Finset.sum_congr rfl
      intro a _ha
      exact hinner k h a

end WP.V5.OrbitalRankless
