import Papers.WP.Proof.Local.TwoRootIndependentKernel.Admissible
import Papers.WP.Proof.Local.TwoRootJointMatching.Weights

/-! Actual source WP pair domination by the ONE joint pattern universe,
with the TWO separate physical slot factorials retained exactly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.JointPositiveKernel
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.TwoRootContraction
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
/-- The actual eligible two-root WP value is bounded by one shared
nominal-pattern sum with EXACT 1/(k1! k2!). Actual genera/cusps/Euler,
connectivity and root caps are retained inside its explicit kernel. -/
theorem actual_eligible_WP_le_joint_kernel {n r k1 k2 : ℕ}
    (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn : D.ConnectedWithin Finset.univ) (g M : ℕ)
    (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components)
    (hLarge : 2*(M+2)<g) (rho : Fin 2→Fin D.components)
    (he : WP.V5.Stage1.PairCutCover.Eligible D M rho)
    (L1 : Fin k1≃CarrierSide D (rho 0)) (L2 : Fin k2≃CarrierSide D (rho 1))
    (x : PositiveLengths r) (R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∫⁻Y : PieceTuple (G:=G) D x.val,
      componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
      componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
        ∂pieceWP (G:=G) D x.val)≤
      ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑'p : SlotPattern (k1+k2),∑'N : NormalMatching D (rho 0) (rho 1) p,
          admissiblePositiveKernel F g M p
            (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).1
            (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).2.1
            x R S hR hS j k hj hk f q:=by
  have hcd : rho 0≠rho 1:=fun hh=>(by decide : (0 : Fin 2)≠1) (he.1 hh)
  have hExt:=eligible_contracted_hasExterior D rho he hConn g hEuler hLarge
  have hCover : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=rho 0 ∨ D.edgeVertex (e,b)=rho 1:=by
    intro e
    obtain ⟨b,i,hbi⟩:=he.2.2 e
    refine ⟨b,?_⟩
    fin_cases i
    · exact Or.inl hbi
    · exact Or.inr hbi
  let weight : (Σp : SlotPattern (k1+k2),NormalMatching D (rho 0) (rho 1) p)→ℝ≥0∞:=fun N=>
    admissiblePositiveKernel F g M N.1
      (completeAllocationMatchingEquiv D (rho 0) (rho 1) N.1 N.2).1
      (completeAllocationMatchingEquiv D (rho 0) (rho 1) N.1 N.2).2.1
      x R S hR hS j k hj hk f q
  let value : ℝ≥0∞:=∫⁻Y : PieceTuple (G:=G) D x.val,
    componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
    componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
      (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
      ∂pieceWP (G:=G) D x.val
  have hEq (L : Fin k1≃CarrierSide D (rho 0)) (Q : Fin k2≃CarrierSide D (rho 1)) :
      weight (allJointMatchingOfLabs D (rho 0) (rho 1) hcd L Q hExt hConn hCover)=value:=by
    exact (actual_eligible_product_eq_admissible_kernel W0 S0 F hF D st hConn g M hEuler rho he
      _ (allJointMatchingOfLabs D (rho 0) (rho 1) hcd L Q hExt hConn hCover).2
      x R S hR hS j k hj hk f q).symm
  have h:=normalized_weighted_joint_matching_sum_le D (rho 0) (rho 1) hcd hExt hConn hCover weight
  simp_rw [hEq] at h
  rw [physical_label_pair_value D (rho 0) (rho 1) L1 L2 value] at h
  simpa only [weight,ENNReal.tsum_sigma'] using h

end WP.V5.Stage1.JointPositiveKernel
