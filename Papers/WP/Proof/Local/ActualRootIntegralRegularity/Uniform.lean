import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Error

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






open WP.V5.CutEdgeReindex WP.V5.OuterAssembly WP.V5.SourceSlotRealization WP.V5.NativeRootBudget
open Filter
open scoped _root_.Topology

include hF in
/-- Numeric uniform density convergence transfers to the ACTUAL signed
source fibre integrals uniformly over ALL bounded Borel window tests of
norm at most one. This is an internal transfer lemma: its numerical
hypothesis must be discharged on the original complete allocation kernel. -/
theorem actual_signed_root_uniform_transfer
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j){k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (hBudget:2*h+a+k≤rootCap R j+2)
 (Kn:ℕ→PositiveLengths (Fintype.card p.Edge)→ℝ)
 (K:PositiveLengths (Fintype.card p.Edge)→ℝ)
 (hKn:∀m,Measurable (Kn m))(hK:Measurable K)
 (hLim:TendstoUniformlyOn Kn K atTop
   (physicalBox (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)))):
 ∀ε:ℝ,0<ε→∃N:ℕ,∀m≥N,∀f:BorelWindowTest R j,(∀t,|f.val t|≤1)→
   |∫y,(sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property
       R hR j hj f/wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*
       (∏e,y.val e)*(Kn m y-K y)
     ∂orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))|≤ε:=by
 obtain ⟨C0,hC0,hBound⟩:=actual_signed_density_error_bound W0 S F hF R hR j hj
 let W:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
 let μ:=orderedLengthMeasure (Fintype.card p.Edge) W
 let D:=C0*W^(Fintype.card p.Edge)*μ.real Set.univ
 have hW:0≤W:=by dsimp [W];positivity
 have hD:0≤D:=by dsimp [D];positivity
 intro ε hε
 let δ:=ε/(D+1)
 have hδ:0<δ:=div_pos hε (by linarith)
 have hev:∀ᶠm in atTop,∀y∈physicalBox (Fintype.card p.Edge) W,|Kn m y-K y|<δ:=by
   have ht:=(Metric.tendstoUniformlyOn_iff.mp hLim) δ hδ
   simpa only [Real.dist_eq,abs_sub_comm] using ht
 obtain ⟨N,hN⟩:=eventually_atTop.mp hev
 refine ⟨N,?_⟩
 intro m hm f hf
 have herr:∀y∈physicalBox (Fintype.card p.Edge) W,|Kn m y-K y|≤δ:=
   fun y hy=>(hN m hm y hy).le
 have hb:=(hBound k p h a st hBudget f 1 zero_le_one hf δ (fun y=>Kn m y-K y)
   hδ.le ((hKn m).sub hK) herr).2
 calc
  _≤C0*1*W^(Fintype.card p.Edge)*δ*μ.real Set.univ:=hb
  _=D*δ:=by dsimp [D];ring
  _=D*ε/(D+1):=by dsimp [δ];ring
  _≤ε:=(div_le_iff₀ (by linarith :0<D+1)).mpr (by nlinarith)

end WP.V5.RootRegularity
