import Papers.WP.Proof.Local.TwoRootFiniteAttachmentAggregate.Indices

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

def sampledPlanarIntegral (F:FibreFamily G){k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (d:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (a0 a1:ℕ)(st0:WP.Stable 0 (a0+k1))(st1:WP.Stable 0 (a1+k2))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):ℝ≥0∞:=
  ∫⁻x:PositiveLengths (Fintype.card p.Edge),
    ENNReal.ofReal (sourceWPIntegral F 0 a0 k1 st0 (firstSourceLengths p x).val
      (firstSourceLengths p x).property R hR j hj (positiveTest f)/
      wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths p x).val))*
    ENNReal.ofReal (sourceWPIntegral F 0 a1 k2 st1 (secondSourceLengths p x).val
      (secondSourceLengths p x).property S hS k hk (positiveTest q)/
      wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths p x).val))*
    ENNReal.ofReal (fixedModel P G (twoRootSkeleton p (Equiv.refl _)) (roots p)
      (fun _=>0) d lam x.val)*(∏i,ENNReal.ofReal (x.val i))
    ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)

/-- Dependent WP boundary dimensions are transported by equality elimination,
not by silently identifying two differently typed length vectors. -/
theorem modelIntegral_eq_sampled (F:FibreFamily G){k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (h d:Fin (Fintype.card (Vertex p)+1)→ℕ)(a0 a1:ℕ)
    (hh:h=(fun _=>0))(hd0:d (selectedRoots p 0)=a0)(hd1:d (selectedRoots p 1)=a1)
    (st0:WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1:WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):
    modelIntegral F p h d st0 st1 R S hR hS j k hj hk f q lam W=
      sampledPlanarIntegral F p d a0 a1
        (by simpa only [hh,hd0] using st0) (by simpa only [hh,hd1] using st1)
        R S hR hS j k hj hk f q lam W:=by
  subst h
  subst a0
  subst a1
  rfl

def planarIntegral (F:FibreFamily G){k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (a0 a1:ℕ)(st0:WP.Stable 0 (a0+k1))(st1:WP.Stable 0 (a1+k2))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):ℝ≥0∞:=
  ∫⁻x:PositiveLengths (Fintype.card p.Edge),
    ENNReal.ofReal (sourceWPIntegral F 0 a0 k1 st0 (firstSourceLengths p x).val
      (firstSourceLengths p x).property R hR j hj (positiveTest f)/
      wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths p x).val))*
    ENNReal.ofReal (sourceWPIntegral F 0 a1 k2 st1 (secondSourceLengths p x).val
      (secondSourceLengths p x).property S hS k hk (positiveTest q)/
      wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths p x).val))*
    ENNReal.ofReal (fixedModel P G (twoRootSkeleton p (Equiv.refl _)) (roots p)
      (fun _=>0) (rootLabels p a0 a1) lam x.val)*(∏i,ENNReal.ofReal (x.val i))
    ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)

theorem positiveLengthEquiv_refl_symm {r:ℕ}(x:PositiveLengths r):
    (positiveLengthEquiv (Equiv.refl (Fin r))).symm x=x:=by
  apply Subtype.ext
  rfl

/-- Dropping only the true cap guard enlarges an NN contribution. The two
actual stability proofs and all source integrals remain the same. -/
theorem zero_genus_term_le_planar (F:FibreFamily G)(M:ℕ)
    {k1 k2:ℕ}(p:SlotPattern (k1+k2))(a0 a1:Fin (M+3))
    (st0:WP.Stable 0 (a0.val+k1))(st1:WP.Stable 0 (a1.val+k2))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):
    indexTerm F M p ((fun _=>0),![a0,a1]) R S hR hS j k hj hk f q lam W≤
      planarIntegral F p a0.val a1.val st0 st1 R S hR hS j k hj hk f q lam W:=by
  unfold indexTerm
  dsimp only
  split
  · rename_i hs
    have hh:rootLabels p ((0:Fin (M+3))).val ((0:Fin (M+3))).val=(fun _=>0):=by
      simpa only [Fin.val_zero] using rootLabels_zeros p
    have hd0:rootLabels p (![a0,a1] 0).val (![a0,a1] 1).val (selectedRoots p 0)=a0.val:=by
      simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using rootLabels_zero p a0.val a1.val
    have hd1:rootLabels p (![a0,a1] 0).val (![a0,a1] 1).val (selectedRoots p 1)=a1.val:=by
      simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using rootLabels_one p a0.val a1.val
    apply le_of_eq
    have he:=modelIntegral_eq_sampled F p _ _ a0.val a1.val hh hd0 hd1 hs.1 hs.2.1
      R S hR hS j k hj hk f q lam W
    simpa only [sampledPlanarIntegral,planarIntegral,Matrix.cons_val_zero,Matrix.cons_val_one] using he
  · exact zero_le

theorem zero_genus_term_eq_zero_of_unstable (F:FibreFamily G)(M:ℕ)
    {k1 k2:ℕ}(p:SlotPattern (k1+k2))(a0 a1:Fin (M+3))
    (hst:¬WP.Stable 0 (a0.val+k1) ∨ ¬WP.Stable 0 (a1.val+k2))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):
    indexTerm F M p ((fun _=>0),![a0,a1]) R S hR hS j k hj hk f q lam W=0:=by
  unfold indexTerm
  dsimp only
  split
  · rename_i hs
    have hh:rootLabels p ((0:Fin (M+3))).val ((0:Fin (M+3))).val=(fun _=>0):=by
      simpa only [Fin.val_zero] using rootLabels_zeros p
    have hd0:rootLabels p (![a0,a1] 0).val (![a0,a1] 1).val (selectedRoots p 0)=a0.val:=by
      simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using rootLabels_zero p a0.val a1.val
    have hd1:rootLabels p (![a0,a1] 0).val (![a0,a1] 1).val (selectedRoots p 1)=a1.val:=by
      simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using rootLabels_one p a0.val a1.val
    rcases hst with hst|hst
    · exact (hst (by simpa only [hh,hd0] using hs.1)).elim
    · exact (hst (by simpa only [hh,hd1] using hs.2.1)).elim
  · rfl

variable (W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)(F:FibreFamily G)
  (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
theorem fixed_cusp_pattern_sum_le_product (M k1 k2:ℕ)(a0 a1:Fin (M+3))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam:ℝ)(hlam:0<lam)(W:ℝ):
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
        indexTerm F M p ((fun _=>0),![a0,a1]) R S hR hS j k hj hk f q lam W else 0)≤
      stableAttachmentMass F a0.val k1 R hR j hj f lam W*
      stableAttachmentMass F a1.val k2 S hS k hk q lam W := by
  by_cases st0:WP.Stable 0 (a0.val+k1)
  · by_cases st1:WP.Stable 0 (a1.val+k2)
    · simp only [stableAttachmentMass,dite_eq_left st0,dite_eq_left st1]
      have hterm (p:SlotPattern (k1+k2)):
          (if (twoRootSkeleton p (Equiv.refl _)).Connected then
            indexTerm F M p ((fun _=>0),![a0,a1]) R S hR hS j k hj hk f q lam W else 0)≤
          (if (twoRootSkeleton p (Equiv.refl _)).Connected then
            planarIntegral F p a0.val a1.val st0 st1 R S hR hS j k hj hk f q lam W else 0):=by
        split_ifs
        · exact zero_genus_term_le_planar F M p a0 a1 st0 st1 R S hR hS j k hj hk f q lam W
        · exact le_rfl
      have hsum : (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
          planarIntegral F p a0.val a1.val st0 st1 R S hR hS j k hj hk f q lam W else 0)=
          ∑p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
            planarIntegral F p.val a0.val a1.val st0 st1 R S hR hS j k hj hk f q lam W:=by
        rw [←Finset.sum_filter]
        exact Finset.sum_subtype _ (fun p=>by simp) _
      calc
        _≤((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
          (∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
            planarIntegral F p a0.val a1.val st0 st1 R S hR hS j k hj hk f q lam W else 0):=
          mul_le_mul' le_rfl (Finset.sum_le_sum (fun p _=>hterm p))
        _≤_:=by
          rw [hsum]
          exact actual_planar_model_integrals_le_product W0 S0 F hF
            (fun p=>rootLabels p.val a0.val a1.val) a0.val a1.val
            (fun p=>rootLabels_zero p.val _ _) (fun p=>rootLabels_one p.val _ _)
            st0 st1 lam hlam W R S hR hS j k hj hk f q
    · have hz (p:SlotPattern (k1+k2)):=zero_genus_term_eq_zero_of_unstable F M p a0 a1
        (Or.inr st1) R S hR hS j k hj hk f q lam W
      simp only [hz,ite_self,Finset.sum_const_zero,mul_zero]
      exact zero_le
  · have hz (p:SlotPattern (k1+k2)):=zero_genus_term_eq_zero_of_unstable F M p a0 a1
      (Or.inl st0) R S hR hS j k hj hk f q lam W
    simp only [hz,ite_self,Finset.sum_const_zero,mul_zero]
    exact zero_le

end WP.V5.Stage1.PairFiniteAttachment
