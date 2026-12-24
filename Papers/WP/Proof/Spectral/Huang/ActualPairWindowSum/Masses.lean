import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.Partition
import Papers.WP.Proof.Local.ActualOrbitalVolumeProduct.Root
import Papers.WP.Proof.Local.ActualOrbitalTypeBudget.Budget

/-! Exact TWO actual root WP masses and SAME M averages. Genuine signed
root L1 is supplied by the sole root_nn_integral owner before conversion;
no positive-volume division or desired integral identity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHPairWindows
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut WP.V5.CutOrbital
open WP.V5.AHPairCut WP.V5.OrbitalVolume WP.V5.OrbitalChildProduct WP.V5.Stage1

/-- True two-root physical masses combine with EVERY other child mass
exactly once. The identity includes zero-mass/zero-positive-slot cases. -/
theorem pair_root_mass_product
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M) {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (hValue:∀c,(∃i,i∉zeroSlots D c) →
      ∀(f:ℝ→ℝ)(T:ℝ)
        (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
        (p:MarkedCarrierPoint W0)(C:PSL2),
        t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
          (markedImage p.representation).val.group →
        F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T)
    (hZero:∀c,¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0)
    (c d:Fin D.components) (hcd:c≠d) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C)
    (hfn:∀c z,0≤F c f T z) (hqn:∀c z,0≤F c q S z)
    (hf0:∀t,0≤f t) (_hq0:∀t,0≤q t):
    (∏i∈(Finset.univ.erase c).erase d,
      G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i) univ)*
    (∫⁻Y:G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c),
      ENNReal.ofReal (F c f T
        (moduliSlice (pieceReference W0 D st c) (cutLengthFace D x c)
          (((Slices.typeSource _ _ (st c)).toOriginal _ (cutLengthFace D x c).nonnegative).symm Y)))
      ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c))*
    (∫⁻Y:G.Moduli (D.genus d) (D.boundaryCount d) (D.boundaryLengths x.val d),
      ENNReal.ofReal (F d q S
        (moduliSlice (pieceReference W0 D st d) (cutLengthFace D x d)
          (((Slices.typeSource _ _ (st d)).toOriginal _ (cutLengthFace D x d).nonnegative).symm Y)))
      ∂G.wpMeasure (D.genus d) (D.boundaryCount d) (D.boundaryLengths x.val d))=
    ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st c x f T*rootAverage M D st d x q S):=by
  rw [root_nn_integral W0 Slices M N D st F hValue hZero c x f T B hf hfn,
    root_nn_integral W0 Slices M N D st F hValue hZero d x q S C hq hqn]
  let V(i:Fin D.components):=wpVolume G (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i)
  have hV(i:Fin D.components):0≤V i:=ENNReal.toReal_nonneg
  have hMass(i:Fin D.components):
      G.wpMeasure (D.genus i) (D.boundaryCount i) (D.boundaryLengths x.val i) univ=ENNReal.ofReal (V i):=
    (ENNReal.ofReal_toReal (G.finite_volume _ _ _ (st i) (cutLengthFace D x i).nonnegative)).symm
  simp_rw [hMass]
  change (∏i∈(Finset.univ.erase c).erase d,ENNReal.ofReal (V i))*
    ENNReal.ofReal (V c*rootAverage M D st c x f T)*
    ENNReal.ofReal (V d*rootAverage M D st d x q S)=_
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _=>hV i),
    ←ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _=>hV i)),
    ←ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg (fun i _=>hV i))
      (mul_nonneg (hV c) (WP.V5.OrbitalTypeBudget.rootAverage_nonnegative M D st c x f T hf0)))]
  apply congrArg ENNReal.ofReal
  have hd:d∈Finset.univ.erase c:=by simp only [Finset.mem_erase,Finset.mem_univ,and_true];exact hcd.symm
  have hp:(∏i∈(Finset.univ.erase c).erase d,V i)*V c*V d=D.volumeProduct G x.val:=by
    calc
      _=(V d*∏i∈(Finset.univ.erase c).erase d,V i)*V c:=by ring
      _=(∏i∈Finset.univ.erase c,V i)*V c:=by rw [Finset.mul_prod_erase _ V hd]
      _=∏i∈Finset.univ,V i:=Finset.prod_erase_mul _ V (Finset.mem_univ c)
      _=D.volumeProduct G x.val:=rfl
  calc
    _=((∏i∈(Finset.univ.erase c).erase d,V i)*V c*V d)*
      rootAverage M D st c x f T*rootAverage M D st d x q S:=by ring
    _=_:=by rw [hp]

/-- ALL actual eligible ordered roots now have the SAME physical full
volume product and the TWO actual M averages. The true Pi and root L1
identities are applied internally, with each physical mass/Jacobian once. -/
theorem actual_pair_inner_volume_product
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M) {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ)
    (hF:∀c,
      (¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0) ∧
      (∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →Measurable (F c f T)) ∧
      ((∃i,i∉zeroSlots D c) →
        (∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
          ∃(p:MarkedCarrierPoint W0)(C:PSL2),
            t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
              (markedImage p.representation).val.group) ∧
        ∀(f:ℝ→ℝ)(T:ℝ)
          (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
          (p:MarkedCarrierPoint W0)(C:PSL2),
          t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
            (markedImage p.representation).val.group →
          F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T))
    (Mcap:ℕ) (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C) (hfn:∀t,0≤f t) (hqn:∀t,0≤q t):
    (∫⁻Y:PieceTuple (G:=G) D x.val,
      ENNReal.ofReal (pairCutOrbitalSum W0 Slices D st F Mcap f q T S ⟨x,Y⟩)
        ∂pieceWP (G:=G) D x.val)=
    ∑roots:Fin 2→Fin D.components,if PairCutCover.Eligible D Mcap roots then
      ENNReal.ofReal (D.volumeProduct G x.val*
        rootAverage M D st (roots 0) x f T*rootAverage M D st (roots 1) x q S) else 0:=by
  have hnf(c:Fin D.components)(z:PieceTotal W0 D st c):0≤F c f T z:=
    component_nonnegative_of_actual_values W0 Slices M D st F
      (fun c=>(hF c).1) (fun c hp=>((hF c).2.2 hp).1)
      (fun c hp=>((hF c).2.2 hp).2) f T hfn c z
  have hnq(c:Fin D.components)(z:PieceTotal W0 D st c):0≤F c q S z:=
    component_nonnegative_of_actual_values W0 Slices M D st F
      (fun c=>(hF c).1) (fun c hp=>((hF c).2.2 hp).1)
      (fun c hp=>((hF c).2.2 hp).2) q S hqn c z
  rw [full_pair_product_lintegral W0 Slices D st F Mcap f q T S
    (fun c=>(hF c).2.1 f T B hf) (fun c=>(hF c).2.1 q S C hq) hnf hnq x]
  apply Finset.sum_congr rfl
  intro roots _hroots
  by_cases he:PairCutCover.Eligible D Mcap roots
  · simp only [he,ite_true]
    exact pair_root_mass_product W0 Slices M N D st F
      (fun c hp=>((hF c).2.2 hp).2) (fun c=>(hF c).1)
      (roots 0) (roots 1) (fun hh=>Fin.zero_ne_one (he.1 hh)) x f q T S B C hf hq hnf hnq hfn hqn
  · simp only [he,ite_false]

end WP.V5.AHPairWindows
