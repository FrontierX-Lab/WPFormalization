import Papers.WP.Proof.Local.PatternKernel.EdgeKernel
import Papers.WP.Proof.Local.SlotMatching.Equivalence

/-! Every original nominal matching carries the SAME actual signed root
WP kernel in its own physical edge order. -/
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
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.Stage1.CutBoundary WP.V5.BoundaryRelabelProposal.Actual
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))(M:NominalMatching D c p)

include st in
/-- Stability of EVERY nominal child is a derived fact from the actual
complete matching, not a restriction or result field on the matching data. -/
theorem nominal_stable : ∀v,WP.Stable
 (((skeleton p).cutData M.1 M.2.1).genus v) (((skeleton p).cutData M.1 M.2.1).boundaryCount v) := by
 intro v
 have h:=(M.2.2.2.val.stable st) v
 simpa only [complete_boundary_count] using h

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

/-- Literal actual child-WP kernel and ONE physical Jacobian in the
nominal source edge order. Both germs of every loop remain in the object. -/
def nominalSignedKernel (x:Fin r→ℝ)(hx:∀i,0≤x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
 actualChildSignedFactor F ((skeleton p).cutData M.1 M.2.1) (nominal_stable D c p st M)
   (root p) (x∘M.2.2.1.symm) (fun i=>hx (M.2.2.1.symm i)) R hR j hj f*
   ∏i,x (M.2.2.1.symm i)

include hF in
/-- EVERY nominal matching has the same actual value, by the whole
isomorphism and the true physical edge/boundary coordinate transports. -/
theorem nominal_signed_kernel_eq (x:Fin r→ℝ)(hx:∀i,0≤x i)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
 nominalSignedKernel D c p st M F x hx R hR j hj f=
   actualChildSignedFactor F D st c x hx R hR j hj f*(∏i,x i) := by
 rcases M with ⟨gen,cusps,e,I,hr⟩
 let Q:MulticurveCutData n (Fintype.card p.Edge):=(skeleton p).cutData gen cusps
 let sq:∀v,WP.Stable (Q.genus v) (Q.boundaryCount v):=
   nominal_stable D c p st ⟨gen,cusps,e,I,hr⟩
 let y:=x∘e.symm
 have hy:∀i,0≤y i:=fun i=>hx (e.symm i)
 have hxy:y∘e=x:=by funext i;exact congrArg x (e.symm_apply_apply i)
 have hi:=isomorphism_actual_signed_factor W0 S F hF I st c x hx R hR j hj f
 rw [hr] at hi
 have he:=edge_signed_factor W0 S F hF Q e sq (root p) y hy R hR j hj f
 have hv:(⟨y∘e,fun i=>hy (e i)⟩:{z:Fin r→ℝ //∀i,0≤z i})=⟨x,hx⟩:=Subtype.ext hxy
 have hc:=congrArg (fun z:{z:Fin r→ℝ //∀i,0≤z i}=>
   actualChildSignedFactor F (edgePullback Q e) (edgePullback_stable Q e sq) (root p)
     z.val z.property R hR j hj f) hv
 have he':actualChildSignedFactor F (edgePullback Q e) (edgePullback_stable Q e sq) (root p)
     x hx R hR j hj f=actualChildSignedFactor F Q sq (root p) y hy R hR j hj f:=
   hc.symm.trans he
 change actualChildSignedFactor F Q sq (root p) y hy R hR j hj f*(∏i,x (e.symm i))=_
 rw [←he',←hi,physical_jacobian]

end WP.V5.PatternKernel
