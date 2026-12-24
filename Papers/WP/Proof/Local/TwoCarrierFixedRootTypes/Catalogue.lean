import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.Actual
import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.FullPool
import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.Pooled
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Coverage
import Papers.WP.Proof.Local.TwoRootPooledCodes.Catalogue

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairFixedTypes
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.FullJointMatching WP.V5.SourceUnbox WP.V5.Stage1.FullPairAdmissible
open WP.V5.Stage1.TwoRootSkeleton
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

include hF in
/-- Fixed ordered carrier types in the ORIGINAL actual root-pair WP
catalogue. The full type-filtered allocation kernel, including b=0,
has exactly the TWO original slot factorials and no factor two. -/
theorem fixed_types_catalogue_WP_eq_full_kernel (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r M : ℕ) (k1 k2 : ℕ) (typeGenus typeCusps:Fin 2→ℕ) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑o : T.Orbit g n r,T.coefficient o*
      (∑rho : Fin 2→Fin (T.cut o).components,
        if Matches (T.cut o) rho typeGenus typeCusps then
        (if WP.V5.Stage1.PairCutCover.Eligible (T.cut o) M rho ∧
          Fintype.card (CarrierSide (T.cut o) (rho 0))=k1 ∧
          Fintype.card (CarrierSide (T.cut o) (rho 1))=k2 then
          (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
            componentFibre W0 S0 (T.cut o) (T.cut_stable o) R j
              (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
              (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
            componentFibre W0 S0 (T.cut o) (T.cut_stable o) S k
              (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
              (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
              ∂pieceWP (G:=G) (T.cut o) x.val) else 0) else 0))=
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ((∑'p:SlotPattern (k1+k2),
        ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e:Fin r≃Fin (Fintype.card p.Edge),
            if Matches ((twoRootSkeleton p e).cutData a.1 a.2) (selectedRoots p) typeGenus typeCusps then
              admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q else 0)+
       (∑'p:EmptyPatternIndex (k1+k2),∑'h0:ℕ,∑'h1:ℕ,∑'cs:Fin n→Fin 2,
          ∑'e:Fin r≃Fin (Fintype.card (EmptyPair p.val)),
            if Matches (@emptyNominalCut n r k1 k2 p.val p.property e h0 h1 cs) (fun i:Fin 2=>i)
              typeGenus typeCusps then
              emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs e g M x R S hR hS j k hj hk f q else 0)):=by
  calc
    _=∑o : T.Orbit g n r,T.coefficient o*
        (((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
          ∑'p : FullSlotPattern (k1+k2),∑'rho : Fin 2→Fin (T.cut o).components,
            ∑'N : FullMatching (T.cut o) (rho 0) (rho 1) p,
              if Matches (T.cut o) rho typeGenus typeCusps then
                fullAdmissiblePositiveKernel F (T.cut o) (rho 0) (rho 1) p N g M x R S hR hS j k hj hk f q else 0):=by
      apply Finset.sum_congr rfl
      intro o _ho
      apply congrArg (fun z:ℝ≥0∞=>T.coefficient o*z)
      exact fixed_types_actual_WP_eq_full_codes W0 S0 F hF (T.cut o) (T.cut_stable o)
        (T.cut_connected o) g M (T.cut_euler o) k1 k2 typeGenus typeCusps x R S hR hS j k hj hk f q
    _=(((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ∑o:T.Orbit g n r,T.coefficient o*
          (∑'p:FullSlotPattern (k1+k2),∑'rho:Fin 2→Fin (T.cut o).components,
            ∑'N:FullMatching (T.cut o) (rho 0) (rho 1) p,
              if Matches (T.cut o) rho typeGenus typeCusps then
                fullAdmissiblePositiveKernel F (T.cut o) (rho 0) (rho 1) p N g M x R S hR hS j k hj hk f q else 0)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _ho
      exact mul_left_comm _ _ _
    _=_:=by
      apply congrArg (fun z:ℝ≥0∞=>((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*z)
      exact fixed_types_full_pooled F g M x R S hR hS j k hj hk f q T typeGenus typeCusps

end WP.V5.Stage1.PairFixedTypes
