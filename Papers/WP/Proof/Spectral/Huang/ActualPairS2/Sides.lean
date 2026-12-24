import Papers.WP.Proof.Spectral.Huang.ActualPairKernel.Labels
import Papers.WP.Proof.Spectral.Huang.ActualPairLeading.Leading

/-! The actual AH root-slot dictionary for the literal two-colour skeleton.
Every side and both shared-seam germs are retained. The WP boundary map,
not a scalar-volume symmetry alone, supplies the AH covariance. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PositivePairSource
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- An arbitrary COMPLETE geometric root labelling differs from sideLab by
its actual finite permutation. Stability and every physical slot stay fixed. -/
theorem actual_average_along_complete_lab {r q k:ℕ}(S:CutSkeleton r q)(c:Fin q)
 (lab:Fin k≃{e:Fin r×Fin 2 //S.edgeVertex e=c})(a:ℕ)
 (st0:Stable 0 (a+S.degree c))(st:Stable 0 (a+k))
 (y:PositiveLengths r)(f:ℝ→ℝ)(T:ℝ):
 huangCarrierFibre G M 0 a (S.degree c) st0 (physicalLengths S y.val c) f T=
 huangCarrierFibre G M 0 a k st (fun i=>y.val (lab i).val.1) f T:=by
 have hd:S.degree c=k:=by
  change Fintype.card {e:Fin r×Fin 2 //S.edgeVertex e=c}=k
  simpa only [Fintype.card_fin] using (Fintype.card_congr lab).symm
 subst k
 let sigma:Equiv.Perm (Fin (S.degree c)):=lab.trans (sideLab S c).symm
 have hx:∀i,0<physicalLengths S y.val c i:=fun i=>y.property (sideLab S c i).val.1
 have he:(physicalLengths S y.val c)∘sigma=(fun i=>y.val (lab i).val.1):=by
  funext i
  change y.val ((sideLab S c) ((sideLab S c).symm (lab i))).val.1=_
  rw [Equiv.apply_symm_apply]
 rw [←he]
 exact WP.V5.OrbitalPair.actual_average_physical_permutation
  W0 Slices M N 0 a (S.degree c) st0 _ hx sigma f T

variable {k1 k2:ℕ}(p:SlotPattern (k1+k2))
local notation "S2"=>twoRootSkeleton p (Equiv.refl _)

include W0 Slices N in
theorem actual_first_root_average (a:ℕ)(st0:Stable 0 (a+(S2).degree (selectedRoots p 0)))
 (st:Stable 0 (a+k1))(y:PositiveLengths (Fintype.card p.Edge))(f:ℝ→ℝ)(T:ℝ):
 huangCarrierFibre G M 0 a ((S2).degree (selectedRoots p 0)) st0
  (physicalLengths (S2) y.val (selectedRoots p 0)) f T=
 huangCarrierFibre G M 0 a k1 st (firstSourceLengths p y).val f T:=by
 let sigma:Fin 0→Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex p)+1):=Fin.elim0
 let lab:=independentFirstLab p (Equiv.refl _) (fun _=>0) sigma
 have he:=actual_average_along_complete_lab W0 Slices M N (S2) (selectedRoots p 0) lab a st0 st y f T
 have hv:=WP.V5.Stage1.PairKernelFold.independent_first_source_vector
  p (Equiv.refl _) (fun _=>0) sigma y
 have hy:positiveLengthEquiv (Equiv.refl _).symm y=y:=by apply Subtype.ext;rfl
 rw [hy] at hv
 rw [hv]
 exact he

include W0 Slices N in
theorem actual_second_root_average (a:ℕ)(st0:Stable 0 (a+(S2).degree (selectedRoots p 1)))
 (st:Stable 0 (a+k2))(y:PositiveLengths (Fintype.card p.Edge))(f:ℝ→ℝ)(T:ℝ):
 huangCarrierFibre G M 0 a ((S2).degree (selectedRoots p 1)) st0
  (physicalLengths (S2) y.val (selectedRoots p 1)) f T=
 huangCarrierFibre G M 0 a k2 st (secondSourceLengths p y).val f T:=by
 let sigma:Fin 0→Fin (Fintype.card (WP.V5.SourceSlotRealization.Vertex p)+1):=Fin.elim0
 let lab:=independentSecondLab p (Equiv.refl _) (fun _=>0) sigma
 have he:=actual_average_along_complete_lab W0 Slices M N (S2) (selectedRoots p 1) lab a st0 st y f T
 have hv:=WP.V5.Stage1.PairKernelFold.independent_second_source_vector
  p (Equiv.refl _) (fun _=>0) sigma y
 have hy:positiveLengthEquiv (Equiv.refl _).symm y=y:=by apply Subtype.ext;rfl
 rw [hy] at hv
 rw [hv]
 exact he

end WP.V5.OrbitalS2
