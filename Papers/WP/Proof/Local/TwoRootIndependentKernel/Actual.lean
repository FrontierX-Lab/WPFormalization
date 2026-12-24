import Papers.WP.Proof.Local.TwoRootIndependentKernel.Kernel

/-! Discharge the actual constant-on-complete-matching weight condition:
the original pieceWP product equals the independent joint allocation kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.JointPositiveKernel
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.ActualSupportFunctor WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair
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
/-- The actual full pieceWP integral is precisely the joint kernel weight
used by the coefficient-one pooled catalogue law. Every outside mass,
original cusp label, root colour and shared physical coordinate is retained. -/
theorem actual_positive_product_eq_independent_kernel {n r k1 k2 : ℕ}
    (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c d : Fin D.components) (p : SlotPattern (k1+k2)) (M : NormalMatching D c d p)
    (x : PositiveLengths r) (R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∫⁻Y : PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal c ⟨x,Y⟩*
      componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal d ⟨x,Y⟩
        ∂pieceWP (G:=G) D x.val)=
      independentPositiveKernel F p (completeAllocationMatchingEquiv D c d p M).1
        (completeAllocationMatchingEquiv D c d p M).2.1 x R S hR hS j k hj hk f q:=by
  let N:=completeAllocationMatchingEquiv D c d p M
  let E:=(twoRootSkeleton p N.2.1).cutData N.1.1 N.1.2
  let I : D.Isomorphism E:=N.2.2.val
  have hr0 : I.vertexEquiv c=selectedRoots p 0:=N.2.2.property 0
  have hr1 : I.vertexEquiv d=selectedRoots p 1:=N.2.2.property 1
  have hst : ∀v,WP.Stable (E.genus v) (E.boundaryCount v):=I.stable st
  have hg0 : E.genus (selectedRoots p 0)=D.genus c:=by
    simpa only [hr0] using I.genus_eq c
  have hg1 : E.genus (selectedRoots p 1)=D.genus d:=by
    simpa only [hr1] using I.genus_eq d
  have hc0 : cuspCount E (selectedRoots p 0)=cuspCount D c:=by
    simpa only [hr0] using (cusp_count_isomorphism D E I c).symm
  have hc1 : cuspCount E (selectedRoots p 1)=cuspCount D d:=by
    simpa only [hr1] using (cusp_count_isomorphism D E I d).symm
  have he : N.2.1=M.2.2.1:=complete_allocation_edge D c d p M
  have hsrc0:=source_integral_congr_indices F (E.genus (selectedRoots p 0))
    (cuspCount E (selectedRoots p 0)) (D.genus c) (cuspCount D c) k1 hg0 hc0
    (stable_cusp_first E (selectedRoots p 0) (independentFirstLab p N.2.1 N.1.1 N.1.2) (hst _))
    (stable_cusp_first D c (firstPhysicalLab D c d p M) (st c))
    (firstSourceLengths p (positiveLengthEquiv N.2.1.symm x))
    (firstSourceLengths p (positiveLengthEquiv M.2.2.1.symm x))
    (by rw [he]) R hR j hj (positiveTest f)
  have hsrc1:=source_integral_congr_indices F (E.genus (selectedRoots p 1))
    (cuspCount E (selectedRoots p 1)) (D.genus d) (cuspCount D d) k2 hg1 hc1
    (stable_cusp_first E (selectedRoots p 1) (independentSecondLab p N.2.1 N.1.1 N.1.2) (hst _))
    (stable_cusp_first D d (secondPhysicalLab D c d p M) (st d))
    (secondSourceLengths p (positiveLengthEquiv N.2.1.symm x))
    (secondSourceLengths p (positiveLengthEquiv M.2.2.1.symm x))
    (by rw [he]) S hS k hk (positiveTest q)
  have hmass:=outside_mass_product_eq G D E I st x.val (fun e=>(x.property e).le) c d
  rw [hr0,hr1] at hmass
  rw [actual_positive_joint_matching_source_product W0 S0 F hF D st c d p M x
    R S hR hS j k hj hk f q,hmass]
  change _=independentPositiveKernel F p N.1 N.2.1 x R S hR hS j k hj hk f q
  dsimp only [E] at hst hsrc0 hsrc1
  simp only [independentPositiveKernel,dite_eq_left hst]
  rw [hsrc0,hsrc1]
  rfl

end WP.V5.Stage1.JointPositiveKernel
