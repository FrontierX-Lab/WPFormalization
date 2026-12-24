import Papers.WP.Proof.Local.PatternKernel.Matching
import Papers.WP.Proof.Local.CutEdgeReindex.LengthMeasure

/-! Genuine physical length-variable change for each whole nominal match.
Integrability transports in both directions on the same physical box. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.PatternKernel
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.Critical
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.Stage1.CutBoundary WP.V5.GenuineChildCut
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}(F:FibreFamily G)
 {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)(p:SlotPattern k)
 (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))(M:NominalMatching D c p)
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)

/-- The same actual nominal source root/exterior product on its own
positive physical edge space, with ONE unnormalized twist Jacobian. -/
def nominalPhysicalKernel (y:PositiveLengths (Fintype.card p.Edge)) : ℝ :=
 actualChildSignedFactor F ((skeleton p).cutData M.1 M.2.1) (nominal_stable D c p st M)
   (root p) y.val (fun i=>(y.property i).le) R hR j hj f*∏i,y.val i

/-- The exact original r-dimensional physical box goes to the pattern's
physical box. Equality includes genuine integrability equivalence. -/
theorem matching_physical_edge_integral (W:ℝ) :
 (Integrable (fun x:PositiveLengths r=>nominalSignedKernel D c p st M F
     x.val (fun i=>(x.property i).le) R hR j hj f)
     ((positiveLengthMeasure (r:=r)).restrict (physicalBox r W)) ↔
   Integrable (nominalPhysicalKernel F D c p st M R hR j hj f)
     ((positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
       (physicalBox (Fintype.card p.Edge) W))) ∧
 (∫x:PositiveLengths r,nominalSignedKernel D c p st M F
     x.val (fun i=>(x.property i).le) R hR j hj f
       ∂(positiveLengthMeasure (r:=r)).restrict (physicalBox r W))=
   ∫y,nominalPhysicalKernel F D c p st M R hR j hj f y
     ∂(positiveLengthMeasure (r:=Fintype.card p.Edge)).restrict
       (physicalBox (Fintype.card p.Edge) W) := by
 let e:=positiveLengthEquiv M.2.2.1.symm
 have eq:(fun x:PositiveLengths r=>nominalSignedKernel D c p st M F
     x.val (fun i=>(x.property i).le) R hR j hj f)=
   (fun x=>nominalPhysicalKernel F D c p st M R hR j hj f (e x)):=rfl
 rw [eq]
 have hMP:=positiveLengthEquiv_box_measurePreserving M.2.2.1.symm W
 exact ⟨hMP.integrable_comp_emb e.measurableEmbedding (g:=nominalPhysicalKernel F D c p st M R hR j hj f),
   hMP.integral_comp e.measurableEmbedding _⟩

end WP.V5.PatternKernel
