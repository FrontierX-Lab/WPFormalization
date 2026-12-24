import Papers.WP.Proof.Local.PatternKernel.SlotAverage

/-! The original k! quotient of ACTUAL signed WP kernels across ALL source
patterns, genus/cusp assignments, ordered edges, and loop germs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.PatternKernel
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.Stage1.CutBoundary
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.SlotQuotient WP.Critical
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
   F g n st L hL R hR j hj f
     ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val))

/-- ONE actual raw family precedes ALL true cuts and tests. Genuine root
WP integrability and the complete source k! quotient are conclusions. -/
theorem exists_actual_family_all_pattern_slot_integrals :
    ∃F:FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
        (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
        (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
        F g n st L hL R hR j hj f
          ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup
              (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
      ∀(n r k:ℕ)(D:MulticurveCutData n r)(c:Fin D.components)
        (he:HasExterior D c)(hConnected:D.ConnectedWithin Finset.univ)
        (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
        (_lab:Fin k≃CarrierSide D c)(st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))
        (x:Fin r→ℝ)(hx:∀i,0≤x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j),
        (let _:=allNominalMatchingFintype (k:=k) D c he hConnected hStar
        Integrable (F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x c)
          (actual_boundary_lengths_nonneg D c x hx) R hR j hj f)
          (G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)) ∧
        (k.factorial:ℝ)⁻¹*
          (∑M:Σp:SlotPattern k,NominalMatching D c p,
            nominalSignedKernel D c M.1 st M.2 F x hx R hR j hj f)=
          actualChildSignedFactor F D st c x hx R hR j hj f*(∏i,x i)) := by
  obtain ⟨F,hF,_hu⟩:=exists_unique_actual_fibre_family W0 S
  have hRep:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
      (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
      (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
      F g n st L hL R hR j hj f
        ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
        WP.V5.ActualSignedFibre.signedFibre
          (WP.V5.ActualCutFibres.representedCoreGroup
            (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val):=
    fun g n st L hL R hR j hj f rho=>(hF.1 g n st L hL R hR j hj f rho).2.2
  refine ⟨F,hRep,?_⟩
  intro n r k D c he hConnected hStar lab st x hx R hR j hj f
  dsimp only
  exact ⟨(hF.2.1 (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x c)
      (actual_boundary_lengths_nonneg D c x hx) R hR j hj f).2,
    actual_all_pattern_slot_average W0 S F hRep D c he hConnected hStar lab st
      x hx R hR j hj f⟩

end WP.V5.PatternKernel
