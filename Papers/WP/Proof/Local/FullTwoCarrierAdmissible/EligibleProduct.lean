import Papers.WP.Proof.Local.FullTwoCarrierAdmissible.FullActual

/-! Discharge the actual constant-on-complete-matching weight condition:
the original pieceWP product equals the independent joint allocation kernel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.FullPairAdmissible
open WP.V5.Stage1.JointPositiveKernel
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.ActualSupportFunctor WP.V5.Stage1.JointMatching
open WP.V5.CutSupport
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairSigned
open WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.FullJointMatching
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
/-- Eligible actual child WP products have the complete all-genus matching
expansion with exactly TWO separate slot factorials, including b=0. -/
theorem actual_eligible_WP_eq_full_admissible_kernel {n r k1 k2:ℕ}
    (D:MulticurveCutData n r)(st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))
    (hConn:D.ConnectedWithin Finset.univ)(g B:ℕ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (rho:Fin 2→Fin D.components)(he:WP.V5.Stage1.PairCutCover.Eligible D B rho)
    (L:Fin k1≃CarrierSide D (rho 0))(Q:Fin k2≃CarrierSide D (rho 1))
    (x:PositiveLengths r)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
      componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
      ∂pieceWP (G:=G) D x.val)=
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑'p:WP.V5.SourceUnbox.FullSlotPattern (k1+k2),∑'N:FullMatching D (rho 0) (rho 1) p,
        fullAdmissiblePositiveKernel F D (rho 0) (rho 1) p N g B x R S hR hS j k hj hk f q:=by
  have hcd:rho 0≠rho 1:=fun hh=>(by decide:(0:Fin 2)≠1) (he.1 hh)
  have hCover:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=rho 0∨D.edgeVertex (e,b)=rho 1:=by
    intro e
    obtain ⟨b,i,hbi⟩:=he.2.2 e
    refine ⟨b,?_⟩
    fin_cases i
    · exact Or.inl hbi
    · exact Or.inr hbi
  let I:=∫⁻Y:PieceTuple (G:=G) D x.val,
    componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
    componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
      (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
    ∂pieceWP (G:=G) D x.val
  have hs:(∑'N:Σp:WP.V5.SourceUnbox.FullSlotPattern (k1+k2),FullMatching D (rho 0) (rho 1) p,
      fullAdmissiblePositiveKernel F D (rho 0) (rho 1) N.1 N.2 g B x R S hR hS j k hj hk f q)=
      ∑'_:Σp:WP.V5.SourceUnbox.FullSlotPattern (k1+k2),FullMatching D (rho 0) (rho 1) p,I:=by
    apply tsum_congr
    intro N
    exact (actual_full_matching_positive_eq_admissible_kernel W0 S0 F hF D st hConn g B hEuler
      rho he N.1 N.2 x R S hR hS j k hj hk f q).symm
  have hc: I=((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑'N:Σp:WP.V5.SourceUnbox.FullSlotPattern (k1+k2),FullMatching D (rho 0) (rho 1) p,
        fullAdmissiblePositiveKernel F D (rho 0) (rho 1) N.1 N.2 g B x R S hR hS j k hj hk f q):=by
    rw [hs]
    exact (full_matching_constant_NN D (rho 0) (rho 1) hcd hCover hConn L Q I).symm
  simpa only [ENNReal.tsum_sigma'] using hc

end WP.V5.Stage1.FullPairAdmissible
