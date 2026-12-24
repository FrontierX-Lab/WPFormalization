import Papers.WP.Proof.Local.ActualStarCutoff.Period
import Papers.WP.Proof.Local.GenuineCutSupport.Native
import Papers.WP.Proof.Local.ActualCutFullSupport.Source
import Papers.WP.Proof.Local.ActualSignedFibre.Conjugacy

/-! Exact source period cutoff for a TRUE native cut and its CURRENT
star child. No weak T.cut tag or alternate record is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.ActualStarCutoff
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.FinitePrimitive
open WP.V5.Local.WordClusters WP.V5.Local.FilledComponent
open WP.V5.CarrierCut WP.V5.PreassignedCut WP.V5.SupportCreator
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (l:SL2Lift (sourceDeck B.surface))
local instance nativeCutoffLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance nativeCutoffLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {r n:ℕ}(kappa:Fin r→Classes.Primitive l.group)(hi:Function.Injective kappa)
 (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
   (Ico 0 (Classes.length l.group (kappa i))))
 (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
 (beta:Fin n≃ParabolicCuspClass l.group)
 (c:Fin (cutData B hc l kappa hi hs hd beta).components)
 (hStar:∀e:Fin r,∃b:Fin 2,(cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c)
local notation "P"=>pieceAt B hc l kappa hi hs hd beta c

open WP.V5.Local.WordLines WP.V5.ActualCutFibre WP.V5.CutFullSupport
open WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.CutComponentFamily WP.V5.CutSupport

local notation "F0"=>FiniteCut.MarkedCut.orderedCut l.group kappa
local notation "hSF"=>FiniteCut.MarkedCut.orderedCut_simple l.group kappa hs
local notation "hDF"=>FiniteCut.MarkedCut.orderedCut_disjoint l.group kappa hd
local notation "z0"=>componentPoint B hc l kappa hi hs hd beta c
local notation "hz0"=>FiniteCut.GlobalFactory.lift_mem l.group F0 _
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "S0"=>componentNativeSurface B hc l kappa hi hs hd beta c
local notation "hS0"=>actual_regularity (sourceGroup B.surface h) l F0 z0 HF hSF hDF hz0
local notation "hC0"=>native_is_core B hc h l F0 hSF hDF z0 hz0
local notation "hI0"=>FiniteCut.pieceDomain_interior_nonempty l.group F0 z0 hz0
local notation "G0"=>WP.V5.Local.JointSupport.sourceCoreGroup S0 hS0 hC0 hI0
local notation "GA"=>actualComponentCoreGroup B hc h l kappa hi hs hd beta c

/-- The actual source-oriented piece and native factory are at the SAME
whole physical image, rather than arbitrary models with matching numeric tags. -/
theorem piece_image_eq_source_native :
 (P).point '' intrinsicInterior (P).model=sourceImage B hc l F0 z0 := by
 rw [sourceImage_eq]
 exact originalPiece_image B hc l F0 hSF hDF z0 hz0

/-- SAME computed effective component subgroup. The identity conjugacy
uses actual sourceDeck, not a chosen reference/fibre equality field. -/
theorem component_identity_conjugacy :
 (G0).val.val.group.map (MulAut.conj (1:PSL2)).toMonoidHom=(GA).val.val.group := by
 have hm:(MulAut.conj (1:PSL2)).toMonoidHom=MonoidHom.id PSL2:=by ext a;simp
 rw [hm,Subgroup.map_id]
 change sourceDeck S0=(componentGroup B hc h l kappa hi hs hd beta c).val.group
 exact actual_sourceDeck (sourceGroup B.surface h) l F0 z0 HF hSF hDF hz0

include hStar in
/-- A bad edge in THIS preassigned true star child contradicts the actual
same-image perimeter budget. No replacement record or WP child is chosen. -/
theorem no_bounded_image_of_bad_edge (R:ℝ)(j:ℕ)
 (hBad:∃e:Fin r,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<B.curves.length (sourceCurve B hc l kappa e)) :
 ¬BoundedSupportImage B hc h l R j (sourceImage B hc l F0 z0) := by
 intro hb
 have hb':BoundedSupportImage B hc h l R j ((P).point '' intrinsicInterior (P).model):=by
   rw [piece_image_eq_source_native]
   exact hb
 obtain ⟨e,he⟩:=hBad
 exact not_lt_of_ge (edge_length_le_of_bounded_image B hc h l kappa hi hs hd beta c hStar R j hb' e) he

include hStar in
/-- NN fibre zero for any nonnegative Borel read test on the SAME actual
component core group, even when its complete frame cover has infinite area. -/
theorem actual_component_NN_zero (R:ℝ)(hR:0≤R)(j:ℕ)
 (hBad:∃e:Fin r,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<B.curves.length (sourceCurve B hc l kappa e))
 (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f) : actualFibre R j f GA=0 := by
 have hn:=no_bounded_image_of_bad_edge B hc h l kappa hi hs hd beta c hStar R j hBad
 have hz:=native_actualFibre_zero B hc h l F0 hSF hDF z0 hz0 hS0 hC0 R hR j hn f hf
 have he:=actualFibre_conjugacy R j f hf G0 GA (1:PSL2)
   (component_identity_conjugacy B hc h l kappa hi hs hd beta c)
 exact he.symm.trans hz

include hStar in
/-- The actual signed integrand is identically zero and truly integrable;
this holds BEFORE integration and does not use a default Bochner zero. -/
theorem actual_component_signed_zero (R:ℝ)(hR:0≤R)(j:ℕ)
 (hBad:∃e:Fin r,4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)<B.curves.length (sourceCurve B hc l kappa e))
 (f:(Fin j→PSL2)→ℝ) :
 (∀fr,signedFrameValue GA R j f fr=0) ∧
   Integrable (signedFrameValue GA R j f) (frameMeasure (GA).val) ∧signedFibre GA R j f=0 := by
 have hn:=no_bounded_image_of_bad_edge B hc h l kappa hi hs hd beta c hStar R j hBad
 have hzero:=native_signedFrameValue_zero B hc h l F0 hSF hDF z0 hz0 hS0 hC0 R hR j hn f
 let eqv:=WP.V5.ActualSignedFibre.actualFrameEquiv (G0).val (GA).val (1:PSL2)
   (component_identity_conjugacy B hc h l kappa hi hs hd beta c)
 have htarget(fr:FrameBundle (GA).val):signedFrameValue GA R j f fr=0:=by
   obtain ⟨fs,hfs⟩:=eqv.surjective fr
   rw [←hfs]
   exact (signedFrameValue_conjugacy G0 GA (1:PSL2)
     (component_identity_conjugacy B hc h l kappa hi hs hd beta c) R j f fs).trans (hzero fs)
 have he:signedFrameValue GA R j f=fun _=>0:=funext htarget
 refine ⟨htarget,?_,?_⟩
 · rw [he]
   exact integrable_zero _ _ _
 · unfold signedFibre
   rw [he,integral_zero]

end WP.V5.ActualStarCutoff
