import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.Observable
import Papers.WP.Proof.Local.TwoCarrierExactWP.ActualMeasurable

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullPairAdmissible
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.FullJointMatching WP.V5.SourceUnbox
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

/-- The explicit complete allocation formula at one physical length vector.
Both branches, all independent genus/cusp labels and edge orderings occur
literally; the two original root-slot factorials are retained. -/
def fullAllocationSum (g n r M:ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
      ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ((∑'p:SlotPattern (k1+k2),
        ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e:Fin r≃Fin (Fintype.card p.Edge),
            admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q)+
       (∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
          ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
            emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q))

open WP.V5.CutEdgeReindex
include hF in
/-- ORIGINAL finite actual orbit integrals EQUAL the joint kernel integral.
The actual Borel root-integral theorem proves finite-catalogue Tonelli; no
measurability result is added as an input or replaced by superadditivity. -/
theorem actual_cut_catalogue_integrals_eq_full_kernels (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r M : ℕ) (W R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑o : T.Orbit g n r,T.coefficient o*
      ∫⁻x : PositiveLengths r,(∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
        OrderedPairCut.pairObservable W0 S0 (T.cut o) (T.cut_stable o) M R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
          ∂pieceWP (G:=G) (T.cut o) x.val)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∫⁻x:PositiveLengths r,fullAllocationSum F g n r M x R S hR hS j k hj hk f q*
        ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W):=by
  let Q : T.Orbit g n r→PositiveLengths r→ℝ≥0∞:=fun o x=>(∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
        OrderedPairCut.pairObservable W0 S0 (T.cut o) (T.cut_stable o) M R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
          ∂pieceWP (G:=G) (T.cut o) x.val)
  let J:=fun x : PositiveLengths r=>∏i,ENNReal.ofReal (x.val i)
  calc
    _=∫⁻x : PositiveLengths r,∑o : T.Orbit g n r,T.coefficient o*(Q o x*J x)
        ∂positiveLengthMeasure.restrict (physicalBox r W):=
by
      have hJ:Measurable J:=Finset.measurable_prod _
        (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
      have hm (o:T.Orbit g n r):Measurable (fun x=>Q o x*J x):=
        (WP.V5.Stage1.TwoCarrierExactWP.measurable_actual_pair_integral W0 S0 F hF (T.cut o) (T.cut_stable o) M
          R S hR hS j k hj hk f q).mul hJ
      rw [lintegral_finsetSum _ (fun o _=>(hm o).const_mul (T.coefficient o))]
      apply Finset.sum_congr rfl
      intro o _ho
      exact (lintegral_const_mul _ (hm o)).symm
    _=(∫⁻x : PositiveLengths r,(∑o : T.Orbit g n r,T.coefficient o*Q o x)*J x
        ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
      apply lintegral_congr_ae
      filter_upwards [] with x
      simp only [Finset.sum_mul,mul_assoc]
    _=_:=by
      apply lintegral_congr_ae
      exact Filter.Eventually.of_forall (fun x=>congrArg
        (fun v:ℝ≥0∞=>v*∏i,ENNReal.ofReal (x.val i))
        (actual_catalogue_WP_eq_full_kernels W0 S0 F hF T g n r M x R S hR hS j k hj hk f q))

end WP.V5.Stage1.FullPairAdmissible
