import Papers.WP.Proof.Local.TwoCarrierTypedWPExpansion.Product
import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.Catalogue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedWP
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.ActualSupportFunctor WP.V5.Stage1.JointMatching
open WP.V5.Stage1.PooledPair
open WP.V5.Stage1.PairTypedChild WP.V5.Stage1.PairFixedTypes
open WP.V5.Stage1.FullPairAdmissible WP.V5.Stage1.FullJointMatching
open WP.V5.CutSupport
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairSigned
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.PairKernelUpper WP.V5.Stage1.PairWPProduct WP.V5.Stage1.PositivePairSource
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

/-- Fixed ordered types in the complete allocation sum. Both exterior
and b=0/two-independent-genus branches retain their original guards. -/
def typedAllocationSum (g n r M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):ℝ≥0∞:=
  ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
   ((∑'p:SlotPattern (k1+k2),
      ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
        ∑'e:Fin r≃Fin (Fintype.card p.Edge),
          if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) tg ta then
            admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)+
    (∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
      ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
        if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs)
            (fun i:Fin 2=>i) tg ta then
          emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0))

include hF in
/-- TRUE original cut WP product at fixed ordered types equals its
complete joint allocation code, with exactly 1/(k1! k2!). -/
theorem actual_typed_catalogue_eq_kernels (T:MulticurveTopology.{u,v,w,z} G H)
    (g n r M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(x:PositiveLengths r)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∑o:T.Orbit g n r,T.coefficient o*
      (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
        typedPairObservable W0 S0 (T.cut o) (T.cut_stable o) M k1 k2 tg ta R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
            ∂pieceWP (G:=G) (T.cut o) x.val))=
    typedAllocationSum F g n r M k1 k2 tg ta x R S hR hS j k hj hk f q:=by
  calc
    _=∑o:T.Orbit g n r,T.coefficient o*
      (∑roots:Fin 2→Fin (T.cut o).components,
        if Matches (T.cut o) roots tg ta then
          (if PairCutCover.Eligible (T.cut o) M roots ∧
            Fintype.card (CarrierSide (T.cut o) (roots 0))=k1 ∧
            Fintype.card (CarrierSide (T.cut o) (roots 1))=k2 then
            (∫⁻Y:PieceTuple (G:=G) (T.cut o) x.val,
              componentFibre W0 S0 (T.cut o) (T.cut_stable o) R j
                (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
                (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (roots 0) ⟨x,Y⟩*
              componentFibre W0 S0 (T.cut o) (T.cut_stable o) S k
                (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
                (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (roots 1) ⟨x,Y⟩
                ∂pieceWP (G:=G) (T.cut o) x.val) else 0) else 0):=by
      apply Finset.sum_congr rfl
      intro o _ho
      apply congrArg (fun z:ℝ≥0∞=>T.coefficient o*z)
      rw [typed_integral_eq_condition_sum W0 S0]
      apply Finset.sum_congr rfl
      intro roots _hr
      by_cases ht:Matches (T.cut o) roots tg ta
      · simp only [Condition,ht,true_and,ite_true]
      · simp only [Condition,ht,false_and,ite_false]
    _=_:=fixed_types_catalogue_WP_eq_full_kernel W0 S0 F hF T g n r M k1 k2 tg ta x
      R S hR hS j k hj hk f q

end WP.V5.Stage1.PairTypedWP
