import Papers.WP.Proof.Local.TwoRootFiniteAttachmentAggregate.Bounds

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairFiniteAttachment
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.LeadingLimit WP.V5.CutEdgeReindex WP.V5.Stage1.PairSourceLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Spectral
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}

theorem sum_guard_two_coordinates {α β γ:Type*}[Fintype α][Fintype β][Fintype γ]
    (p:α→Prop)[DecidablePred p](v:α→β→γ→ℝ≥0∞):
    (∑x,if p x then ∑a,∑b,v x a b else 0)=
      ∑a,∑b,∑x,if p x then v x a b else 0:=by
  calc
    _=(∑x,∑a,∑b,if p x then v x a b else 0):=by
      apply Finset.sum_congr rfl
      intro x _hx
      by_cases h:p x <;> simp only [h,ite_true,ite_false,Finset.sum_const_zero]
    _=_:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _ha
      rw [Finset.sum_comm]

theorem two_finite_attachment_sums (N:ℕ)(A B:ℕ→ℕ→ℝ≥0∞):
    (∑d∈Finset.range N,∑e∈Finset.range N,∑a:Fin N,∑b:Fin N,A d a.val*B e b.val)=
      (∑d∈Finset.range N,∑a∈Finset.range N,A d a)*
      (∑e∈Finset.range N,∑b∈Finset.range N,B e b):=by
  have hA (d:ℕ):(∑a:Fin N,A d a.val)=∑a∈Finset.range N,A d a:=
    (Finset.sum_range (fun a=>A d a)).symm
  have hB (e:ℕ):(∑b:Fin N,B e b.val)=∑b∈Finset.range N,B e b:=
    (Finset.sum_range (fun b=>B e b)).symm
  calc
    _=(∑d∈Finset.range N,∑a:Fin N,∑e∈Finset.range N,∑b:Fin N,A d a.val*B e b.val):=by
      apply Finset.sum_congr rfl
      intro d _hd
      rw [Finset.sum_comm]
    _=(∑d∈Finset.range N,∑a:Fin N,A d a.val)*
        (∑e∈Finset.range N,∑b:Fin N,B e b.val):=by
      symm
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _hd
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _ha
      simp only [Finset.mul_sum]
    _=_:=by simp only [hA,hB]

variable (W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)(F:FibreFamily G)
  (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- The complete frozen finite model is bounded by the TWO finite actual
attachment sums, with exact ordered indexing and coefficient one. -/
theorem finiteModelValue_le_attachment_product (M:ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam:ℝ)(hlam:0<lam)(W:ℝ):
    finiteModelValue F M R S hR hS j k hj hk f q lam W≤
      (∑k1∈Finset.range (M+3),∑a0∈Finset.range (M+3),
        stableAttachmentMass F a0 k1 R hR j hj f lam W)*
      (∑k2∈Finset.range (M+3),∑a1∈Finset.range (M+3),
        stableAttachmentMass F a1 k2 S hS k hk q lam W):=by
  have hpair (k1 k2:ℕ):
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ∑t,indexTerm F M p t R S hR hS j k hj hk f q lam W else 0)≤
      ∑a0:Fin (M+3),∑a1:Fin (M+3),
        stableAttachmentMass F a0.val k1 R hR j hj f lam W*
        stableAttachmentMass F a1.val k2 S hS k hk q lam W:=by
    have hrewrite :
        (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
          ∑t,indexTerm F M p t R S hR hS j k hj hk f q lam W else 0)=
        ∑a0:Fin (M+3),∑a1:Fin (M+3),∑p:SlotPattern (k1+k2),
          if (twoRootSkeleton p (Equiv.refl _)).Connected then
            indexTerm F M p ((fun _=>0),![a0,a1]) R S hR hS j k hj hk f q lam W else 0:=by
      simp_rw [index_sum_eq_planar,sum_two_coordinates]
      exact sum_guard_two_coordinates _ _
    rw [hrewrite]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a0 _ha0
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a1 _ha1
    exact fixed_cusp_pattern_sum_le_product W0 S0 F hF M k1 k2 a0 a1
      R S hR hS j k hj hk f q lam hlam W
  calc
    _≤∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
        ∑a0:Fin (M+3),∑a1:Fin (M+3),
          stableAttachmentMass F a0.val k1 R hR j hj f lam W*
          stableAttachmentMass F a1.val k2 S hS k hk q lam W:=
      Finset.sum_le_sum (fun k1 _=>Finset.sum_le_sum (fun k2 _=>hpair k1 k2))
    _=_:=two_finite_attachment_sums (M+3)
      (fun k1 a0=>stableAttachmentMass F a0 k1 R hR j hj f lam W)
      (fun k2 a1=>stableAttachmentMass F a1 k2 S hS k hk q lam W)

include hF in
/-- Exact complete numeric RHS of the frozen original source bound, copied
literally (only M and W made ordinary parameters), without its outer eps.
The result is the two genuine finite attachment sums, coefficient one. -/
theorem original_finite_model_expression_le_attachment_product (M:ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam:ℝ)(hlam:0<lam)(W:ℝ):
    (∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑p : SlotPattern (k1+k2),(if (twoRootSkeleton p (Equiv.refl _)).Connected then
        ∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)), let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
        let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
          (∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),(let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
            L0.val L0.property R hR j hj (positiveTest f) /
            wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
              (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
            L1.val L1.property S hS k hk (positiveTest q) /
            wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
              (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
          ENNReal.ofReal (fixedModel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d lam x.val))*(∏i,ENNReal.ofReal (x.val i)) ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W))
        else 0 else 0))≤
    (∑k1∈Finset.range (M+3),∑a0∈Finset.range (M+3),
      if st:WP.Stable 0 (a0+k1) then
        ∑i:Fin k1,∫⁻L:PositiveLengths k1,
          ENNReal.ofReal (WP.V5.Stage1.TwoRootWeighted.attachmentDensity P G lam a0 L i
            (sourceWPIntegral F 0 a0 k1 st L.val L.property R hR j hj (positiveTest f)))*
          (∏s,ENNReal.ofReal (L.val s)) ∂positiveLengthMeasure.restrict (physicalBox k1 W)
      else 0)*
    (∑k2∈Finset.range (M+3),∑a1∈Finset.range (M+3),
      if st:WP.Stable 0 (a1+k2) then
        ∑i:Fin k2,∫⁻L:PositiveLengths k2,
          ENNReal.ofReal (WP.V5.Stage1.TwoRootWeighted.attachmentDensity P G lam a1 L i
            (sourceWPIntegral F 0 a1 k2 st L.val L.property S hS k hk (positiveTest q)))*
          (∏s,ENNReal.ofReal (L.val s)) ∂positiveLengthMeasure.restrict (physicalBox k2 W)
      else 0):=by
  exact finiteModelValue_le_attachment_product W0 S0 F hF M
    R S hR hS j k hj hk f q lam hlam W

end WP.V5.Stage1.PairFiniteAttachment
