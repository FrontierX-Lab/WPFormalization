import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.Pairs
import Papers.WP.Proof.Local.ActualFillingAreaCap.Record

/-! Nonzero actual all-repetition orbital supplies the actual root-area
and every same-image common-cut root cap internally. The source support
condition is not an assumed length box, count or statistical result. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.AHCommonMinimum
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.NSSecond WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance activityMinimumDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance activityMinimumFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (h:DeckRegularity B.surface)
include W0 h

/-- Literal original AH activity gives the SAME actual root area <=4T.
The true filling primitive and length bound are extracted from its finite
sum; neither its existence nor any budget is assumed. Signed tests allowed. -/
theorem nonzero_record_area_le (q:StarRecord B hc l beta)
    (f:ℝ→ℝ) (T:ℝ) (hq:recordWeight B hc l beta q f T≠0):
    (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.surface.area univ≤
      ENNReal.ofReal (4*T):=by
  let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  have hn:(∑alpha∈(Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
      primitiveWeight Q.model f T alpha)≠0:=hq
  obtain ⟨alpha,ha,_hWeight⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
  have hFF:FullFilling Q.model Q.boundary alpha:=(Finset.mem_filter.mp ha).2
  have hl:Q.model.curves.length alpha≤T:=
    (Q.model.curves.mem_short T alpha).mp (Finset.mem_filter.mp ha).1
  have hA:=WP.V5.FillingAreaCap.record_fullFilling_area_toReal_le W0 B hc h l beta q alpha hFF
  have hReal:(Q.model.surface.area univ).toReal≤4*T:=
    hA.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  calc
    _=ENNReal.ofReal ((Q.model.surface.area univ).toReal):=by
      rw [Q.model.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)]
    _≤ENNReal.ofReal (4*T):=ENNReal.ofReal_le_ofReal hReal

/-- ANY genuine common-cut child of that SAME physical carrier inherits
its actual type cap from area/GB. No star premise is added to the common
cut and perimeter is never used to bound Euler characteristic. -/
theorem nonzero_record_same_image_child_cap (q:StarRecord B hc l beta)
    (f:ℝ→ℝ) (T:ℝ) (hq:recordWeight B hc l beta q f T≠0) {k:ℕ}
    (kappa:Fin k→Classes.Primitive l.group) (hi:Function.Injective kappa)
    (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
      (Ico 0 (Classes.length l.group (kappa i))))
    (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
    (c:Fin (cutData B hc l kappa hi hs hd beta).components)
    (hImage:recordImage B hc l beta q=
      (pieceAt B hc l kappa hi hs hd beta c).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model):
    2*(cutData B hc l kappa hi hs hd beta).genus c+
      (cutData B hc l kappa hi hs hd beta).boundaryCount c≤
      WP.V5.Stage1.JointTopology.eulerCap (4*T)+2:=by
  let Q:=recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  let C:=pieceAt B hc l kappa hi hs hd beta c
  have hArea:C.model.surface.area univ≤ENNReal.ofReal (4*T):=by
    calc
      _=B.surface.area (C.point '' intrinsicInterior C.model):=
        (pieceAt_region B hc l kappa hi hs hd beta c).area_image.symm
      _=B.surface.area (Q.point '' intrinsicInterior Q.model):=congrArg B.surface.area hImage.symm
      _=Q.model.surface.area univ:=
        (pieceAt_region B hc l (nativeEdges B hc l q.catalogue)
          (nativeEdges_injective B hc l q.catalogue) (nativeEdges_simple B hc l q.catalogue q.simple)
          (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root).area_image
      _≤ENNReal.ofReal (4*T):=nonzero_record_area_le B hc l beta W0 h q f T hq
  have hCap:=(WP.V5.Stage1.JointTopology.topology_bounds_of_physical_area C.model (4*T) hArea).2.1
  have hg:=pieceAt_genus B hc l kappa hi hs hd beta c
  have hb:=sourceBoundaryCount B hc l kappa hi hs hd beta c
  rw [←hg,hb]
  simpa only [C,add_assoc] using hCap

end WP.V5.AHCommonMinimum
