import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Window

/-! The actual signed WP root kernel through ALL classes and EVERY original
complete Euler genus/cusp allocation. No numeric-volume model replaces I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RootRegularity
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
open WP.V5.Spectral WP.V5.GenuineChildCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))





open WP.V5.ExteriorSource WP.V5.RootFunctional WP.V5.SourceSlotRealization
variable {n k:ℕ}(p:SlotPattern k)

/-- The ACTUAL signed root density rebases to its actual volume density.
The positive denominator is proved from same-G geometry; no signed-I limit
or root-volume bound is assumed. This identity includes n=0. -/
theorem literal_kernel_eq_actual_volume_rebase (g h a:ℕ)(st:WP.Stable h (a+k))
 (y:PositiveLengths (Fintype.card p.Edge))(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
 let _ : Finite (ExteriorAllocation p g n h a):=finiteExteriorAllocation p g n h a st
 let _ : Fintype (ExteriorAllocation p g n h a):=Fintype.ofFinite _
 literalExteriorKernel (n:=n) p F g h a st y R hR j hj f=
   (rootIntegralAt p F h a st y R hR j hj f/
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
   ((∏e,y.val e)*∑E:ExteriorAllocation p g n h a,
     wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val)*
       exteriorWeight (G:=G) p g h a E y/cuspVolume G g n):=by
 dsimp only
 let _ : Finite (ExteriorAllocation p g n h a):=finiteExteriorAllocation p g n h a st
 let _ : Fintype (ExteriorAllocation p g n h a):=Fintype.ofFinite _
 let I:=rootIntegralAt p F h a st y R hR j hj f
 let V:=wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val)
 have hV:V≠0:=(actual_root_volume_positive h a k st (WP.V5.ExteriorSeries.positive_slots p)
   (sourceRootLengths p y).val (sourceRootLengths p y).property).ne'
 have hc:I/V*V=I:=div_mul_cancel₀ I hV
 change I*(∏e,y.val e)*(∑E:ExteriorAllocation p g n h a,
   exteriorWeight (G:=G) p g h a E y/cuspVolume G g n)=
   I/V*((∏e,y.val e)*∑E:ExteriorAllocation p g n h a,
     V*exteriorWeight (G:=G) p g h a E y/cuspVolume G g n)
 simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro E _
 calc
  I*(∏e,y.val e)*(exteriorWeight (G:=G) p g h a E y/cuspVolume G g n)=
    (I/V*V)*(∏e,y.val e)*(exteriorWeight (G:=G) p g h a E y/cuspVolume G g n):=by rw [hc]
  _=I/V*((∏e,y.val e)*(V*exteriorWeight (G:=G) p g h a E y/cuspVolume G g n)):=by ring

end WP.V5.RootRegularity
