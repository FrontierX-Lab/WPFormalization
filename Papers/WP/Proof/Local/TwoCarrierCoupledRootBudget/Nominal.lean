import Papers.WP.Proof.Local.TwoRootIndependentKernel.Actual
import Papers.WP.Proof.Local.FullTwoCarrierSource.EmptyKernelActual

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairRootBudget
open WP.V5.Stage1.JointPositiveKernel
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.ActualSupportFunctor WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairSource
open WP.V5.CutSupport
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairSigned WP.V5.Stage1.PositivePairSource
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
/-- The identity COMPLETE matching identifies the SAME nominal exterior
cut product with its independent kernel, without root-budget hypotheses. -/
theorem nominal_actual_pair_eq_independent {n r k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card p.Edge))
    (st:∀c,WP.Stable (((twoRootSkeleton p e).cutData a.1 a.2).genus c)
      (((twoRootSkeleton p e).cutData a.1 a.2).boundaryCount c))
    (x:PositiveLengths r)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻Y:PieceTuple (G:=G) ((twoRootSkeleton p e).cutData a.1 a.2) x.val,
      componentFibre W0 S0 ((twoRootSkeleton p e).cutData a.1 a.2) st R j
        (fun z=>ENNReal.ofReal (extendWindowTest f.val z))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (selectedRoots p 0) ⟨x,Y⟩*
      componentFibre W0 S0 ((twoRootSkeleton p e).cutData a.1 a.2) st S k
        (fun z=>ENNReal.ofReal (extendWindowTest q.val z))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (selectedRoots p 1) ⟨x,Y⟩
          ∂pieceWP (G:=G) ((twoRootSkeleton p e).cutData a.1 a.2) x.val)=
    independentPositiveKernel F p a e x R S hR hS j k hj hk f q:=by
  let D:=(twoRootSkeleton p e).cutData a.1 a.2
  let N:Σb:((Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1))),
      Σu:Fin r≃Fin (Fintype.card p.Edge),RootedMatching D ((twoRootSkeleton p u).cutData b.1 b.2)
        (fun i:Fin 2=>if i=0 then selectedRoots p 0 else selectedRoots p 1) (selectedRoots p):=
    ⟨a,e,⟨MulticurveCutData.Isomorphism.refl D,by intro i;fin_cases i <;>rfl⟩⟩
  let M:NormalMatching D (selectedRoots p 0) (selectedRoots p 1) p:=
    (completeAllocationMatchingEquiv D (selectedRoots p 0) (selectedRoots p 1) p).symm N
  have h:=JointPositiveKernel.actual_positive_product_eq_independent_kernel W0 S0 F hF D st
    (selectedRoots p 0) (selectedRoots p 1) p M x R S hR hS j k hj hk f q
  have he:completeAllocationMatchingEquiv D (selectedRoots p 0) (selectedRoots p 1) p M=N:=
    Equiv.apply_symm_apply _ N
  rw [he] at h
  exact h

include hF in
/-- The literal identity b=0 matching preserves BOTH independent genera,
all original cusp labels and the SAME shared physical edge vector. -/
theorem nominal_empty_actual_pair_eq_kernel {n r k1 k2:ℕ}(p:WP.V5.SourceUnbox.FullSlotPattern (k1+k2))
    (hp:p.blocks=∅)(e:Fin r≃Fin (Fintype.card (EmptyPair p)))(h0 h1:ℕ)(cs:Fin n→Fin 2)
    (st:∀c,WP.Stable ((emptyNominalCut p hp e h0 h1 cs).genus c)
      ((emptyNominalCut p hp e h0 h1 cs).boundaryCount c))
    (x:PositiveLengths r)(R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k):
    (∫⁻Y:PieceTuple (G:=G) (emptyNominalCut p hp e h0 h1 cs) x.val,
      componentFibre W0 S0 (emptyNominalCut p hp e h0 h1 cs) st R j
        (fun z=>ENNReal.ofReal (extendWindowTest f.val z))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (0:Fin 2) ⟨x,Y⟩*
      componentFibre W0 S0 (emptyNominalCut p hp e h0 h1 cs) st S k
        (fun z=>ENNReal.ofReal (extendWindowTest q.val z))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (1:Fin 2) ⟨x,Y⟩
          ∂pieceWP (G:=G) (emptyNominalCut p hp e h0 h1 cs) x.val)=
    emptyPositiveKernel F p hp h0 h1 (WP.Critical.cutCuspHistogram cs 0) (WP.Critical.cutCuspHistogram cs 1)
      (positiveLengthEquiv e.symm x) R S hR hS j k hj hk f q:=by
  let D:=emptyNominalCut p hp e h0 h1 cs
  let M:EmptyMatching D (0:Fin 2) (1:Fin 2) p hp:=
    ⟨cs,e,⟨MulticurveCutData.Isomorphism.refl D,⟨rfl,rfl⟩⟩⟩
  exact actual_empty_positive_eq_kernel W0 S0 F hF D st (0:Fin 2) (1:Fin 2) p hp M
    x R S hR hS j k hj hk f q

end WP.V5.Stage1.PairRootBudget
