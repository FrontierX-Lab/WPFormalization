import Papers.WP.Proof.Local.SourceExcessTypeVanishing.Signed
import Papers.WP.Proof.Local.RootedWindowBijection.Summation

/-! Long physical edges force zero on the SAME original actual star cut.
The preassigned root is transported by the proved genuine bijection. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.RootLength
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.CutSupport WP.V5.ActualSupportFunctor WP.V5.RootedWindows WP.V5.WindowRecords
open WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.FinitePrimitive
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (l:SL2Lift (sourceDeck B.surface))
local instance lengthDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance lengthFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r:ℕ}(beta:Fin n≃ParabolicCuspClass l.group){W:ℝ}

/-- No area budget, alternate record, weak cut tags, bound on f, finite
complete-cover measure or new source property is required. -/
theorem actual_star_long_edge_zero (s:Window B r W)
 (c:Fin (descriptor B hc l beta s).components)
 (hstar:∀e,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=c)
 (R:ℝ)(hR:0≤R)(j:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)
 (hbad:∃e,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<B.curves.length (s.val e)):
 actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l s)
  (nativeTuple_injective B hc l s) (nativeTuple_simple B hc l s)
  (nativeTuple_disjoint B hc l s) beta c)=0:=by
 let a:OrderedRoot B hc l beta r W:=⟨s,⟨c,hstar⟩⟩
 change orderedRootNN B hc h l beta R j f a=0
 rw [orderedRootNN_to]
 by_contra hn
 have hshort:=contributing_record_short B hc h l beta (toUnlabelled B hc l beta a).1
  (originalSupportingPieces B hc l) R hR j f hf hn
 obtain ⟨e,he⟩:=hbad
 have hm:s.val e∈(toUnlabelled B hc l beta a).1.catalogue:=by
  change s.val e∈windowCatalogue B s
  exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
 exact (not_lt_of_ge ((B.curves.mem_short _ _).mp (hshort hm))) he

end WP.V5.RootLength
