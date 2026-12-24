import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.Physical
import Papers.WP.Proof.Combinatorics.CutBoundary.Ordering

/-! OWN source I_f relabelling on the literal cusp-first physical vector.
The approved normal map is geometry only. Both WP integrals and the exact
integer P normalization are consumed here on the already actual family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.BoundaryRelabelProposal.Actual
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.RawFibre WP.V5.Spectral

open WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary

/-- A complete actual boundary bijection in SOURCE order: original cusps
first, then EVERY physical halfside, including both germs of every loop. -/
def cuspFirstOrdering {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
    (lab:Fin k≃CarrierSide D c) : Fin (cuspCount D c+k)≃Fin (D.boundaryCount c) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (cuspEnumeration D c).symm lab).trans
      (Fintype.equivFin (D.Boundary c)))

theorem cuspFirstOrdering_cusp {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
    (lab:Fin k≃CarrierSide D c)(i:Fin (cuspCount D c)) :
    cuspFirstOrdering D c lab (Fin.castAdd k i)=
      (Fintype.equivFin (D.Boundary c)) (Sum.inl ((cuspEnumeration D c).symm i)) := by
  change (Fintype.equivFin (D.Boundary c))
    ((Equiv.sumCongr (cuspEnumeration D c).symm lab)
      (finSumFinEquiv.symm (Fin.castAdd k i)))=_
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem cuspFirstOrdering_side {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
    (lab:Fin k≃CarrierSide D c)(i:Fin k) :
    cuspFirstOrdering D c lab (Fin.natAdd (cuspCount D c) i)=
      (Fintype.equivFin (D.Boundary c)) (Sum.inr (lab i)) := by
  change (Fintype.equivFin (D.Boundary c))
    ((Equiv.sumCongr (cuspEnumeration D c).symm lab)
      (finSumFinEquiv.symm (Fin.natAdd (cuspCount D c) i)))=_
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem boundary_lengths_cusp_first {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
    (lab:Fin k≃CarrierSide D c)(x:Fin r→ℝ) :
    D.boundaryLengths x c∘cuspFirstOrdering D c lab=
      carrierBoundaryLengths (cuspCount D c) (fun i=>x (edgeOf D c lab i)) := by
  funext i
  refine Fin.addCases (fun t=>?_) (fun t=>?_) i
  · simp [Function.comp_apply,cuspFirstOrdering_cusp,MulticurveCutData.boundaryLengths,
      carrierBoundaryLengths]
  · simp [Function.comp_apply,cuspFirstOrdering_side,MulticurveCutData.boundaryLengths,
      carrierBoundaryLengths,edgeOf]

variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (F:FibreFamily G)
  (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f
      ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))


include hF in
/-- Actual WP integral reindexing for any complete finite boundary bijection.
Stability is explicit on both descriptions; no unstable mass-zero shortcut. -/
theorem actual_WP_integral_reindex (g n m:ℕ)(st:WP.Stable g n)(st':WP.Stable g m)
    (L:Fin n→ℝ)(hL:∀i,0≤L i)(L':Fin m→ℝ)(hL':∀i,0≤L' i)
    (e:Fin m≃Fin n)(he:L∘e=L')
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    (∫Y,F g n st L hL R hR j hj f Y ∂G.wpMeasure g n L)=
      ∫Y,F g m st' L' hL' R hR j hj f Y ∂G.wpMeasure g m L' := by
  have hmn:m=n:=by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  obtain ⟨_map,_hMP,hTransport⟩:=actual_family_boundary_transport W0 S F hF g n st L hL e
  have hvec:(⟨L∘e,fun i=>hL (e i)⟩:{L:Fin n→ℝ //∀i,0≤L i})=⟨L',hL'⟩:=Subtype.ext he
  have hv:=congrArg (fun p:{L:Fin n→ℝ //∀i,0≤L i}=>
    ∫Y,F g n st p.val p.property R hR j hj f Y ∂G.wpMeasure g n p.val) hvec
  exact (hTransport R hR j hj f).2.trans hv

include hF in
/-- The ROOT integral in the actual full child WP product is exactly the
original cusp-first source I_f, for each complete physical-slot labelling. -/
theorem actual_component_WP_integral_eq_source {n r k:ℕ}(D:MulticurveCutData n r)
    (c:Fin D.components)(lab:Fin k≃CarrierSide D c)
    (st:WP.Stable (D.genus c) (D.boundaryCount c))
    (st':WP.Stable (D.genus c) (cuspCount D c+k))
    (x:Fin r→ℝ)(hx:∀e,0<x e)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    (∫Y,F (D.genus c) (D.boundaryCount c) st (D.boundaryLengths x c)
      (actual_boundary_lengths_nonneg D c x (fun e=>(hx e).le)) R hR j hj f Y
        ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c))=
      sourceWPIntegral F (D.genus c) (cuspCount D c) k st'
        (fun i=>x (edgeOf D c lab i)) (fun i=>hx (edgeOf D c lab i)) R hR j hj f := by
  exact actual_WP_integral_reindex W0 S F hF (D.genus c) (D.boundaryCount c)
    (cuspCount D c+k) st st' (D.boundaryLengths x c)
    (actual_boundary_lengths_nonneg D c x (fun e=>(hx e).le))
    (carrierBoundaryLengths (cuspCount D c) (fun i=>x (edgeOf D c lab i)))
    (carrier_lengths_nonnegative (cuspCount D c) (fun i=>x (edgeOf D c lab i))
      (fun i=>hx (edgeOf D c lab i))) (cuspFirstOrdering D c lab)
    (boundary_lengths_cusp_first D c lab x) R hR j hj f

end WP.V5.BoundaryRelabelProposal.Actual
