import Papers.WP.Proof.Local.RootedWindowBijection.Canonical

/-! Two actual rooted-cut index spaces, with BOTH inverse identities.
No choice of an alternate good record substitutes for the given root. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.RootedWindows
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.WindowRecords WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (l:SL2Lift (sourceDeck B.surface))
local instance bijDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance bijFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) {W:ℝ}

private theorem record_ext (q t:StarRecord B hc l beta) (hcat:q.catalogue=t.catalogue)
    (hroot:HEq q.root t.root) : q=t := by
  rcases q with ⟨F,hs,hd,c,hc⟩
  rcases t with ⟨K,ts,td,d,ht⟩
  dsimp only at hcat hroot
  subst K
  have hcd:c=d:=eq_of_heq hroot
  subst d
  rfl

theorem fromUnlabelled_toUnlabelled (a:OrderedRoot B hc l beta r W) :
    fromUnlabelled B hc l beta (toUnlabelled B hc l beta a)=a := by
  rcases a with ⟨s,c,hs⟩
  dsimp only [fromUnlabelled,toUnlabelled]
  apply congrArg (fun t:{v:Fin (descriptor B hc l beta s).components //
    ∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=v} =>
      (⟨s,t⟩:OrderedRoot B hc l beta r W))
  apply Subtype.ext
  let kp:=nativeTuple B hc l s
  let ki:=nativeTuple_injective B hc l s
  let ks:=nativeTuple_simple B hc l s
  let kd:=nativeTuple_disjoint B hc l s
  let tp:=nativeEdges B hc l (windowCatalogue B s)
  let ti:=nativeEdges_injective B hc l (windowCatalogue B s)
  let ts:=nativeEdges_simple B hc l (windowCatalogue B s) (window_catalogue_simple B s)
  let td:=nativeEdges_disjoint B hc l (windowCatalogue B s) (window_catalogue_disjoint B s)
  let e:=rootEquiv B hc l kp ki ks kd tp ti ts td beta (canonicalCutEq B hc l s)
  have he:=rootEquiv_symm B hc l kp ki ks kd tp ti ts td beta (canonicalCutEq B hc l s)
  have hcomp:rootEquiv B hc l tp ti ts td kp ki ks kd beta (canonicalCutEq B hc l s).symm (e c)=c:=
    (congrArg (fun f=>f (e c)) he).trans (e.symm_apply_apply c)
  exact hcomp

theorem toUnlabelled_fromUnlabelled (a:UnlabelledWindow B hc l beta r W) :
    toUnlabelled B hc l beta (fromUnlabelled B hc l beta a)=a := by
  rcases a with ⟨q,s,he⟩
  rcases q with ⟨F,fs,fd,c,hstar⟩
  change windowCatalogue B s=F at he
  subst F
  let q:StarRecord B hc l beta:=⟨windowCatalogue B s,fs,fd,c,hstar⟩
  have hroot:(canonicalRecord B hc l beta (fromUnlabelled B hc l beta ⟨q,⟨s,rfl⟩⟩)).root=c:=by
    let kp:=nativeTuple B hc l s
    let ki:=nativeTuple_injective B hc l s
    let ks:=nativeTuple_simple B hc l s
    let kd:=nativeTuple_disjoint B hc l s
    let tp:=nativeEdges B hc l (windowCatalogue B s)
    let ti:=nativeEdges_injective B hc l (windowCatalogue B s)
    let ts:=nativeEdges_simple B hc l (windowCatalogue B s) (window_catalogue_simple B s)
    let td:=nativeEdges_disjoint B hc l (windowCatalogue B s) (window_catalogue_disjoint B s)
    let e:=rootEquiv B hc l kp ki ks kd tp ti ts td beta (canonicalCutEq B hc l s)
    have heq:=rootEquiv_symm B hc l kp ki ks kd tp ti ts td beta (canonicalCutEq B hc l s)
    have hc: e (rootEquiv B hc l tp ti ts td kp ki ks kd beta (canonicalCutEq B hc l s).symm c)=c:=
      (congrArg (fun f=>e (f c)) heq).trans (e.apply_symm_apply c)
    exact hc
  have hq:canonicalRecord B hc l beta (fromUnlabelled B hc l beta ⟨q,⟨s,rfl⟩⟩)=q:=
    record_ext B hc l beta _ _ rfl (heq_of_eq hroot)
  exact Sigma.ext hq (heq_of_eq (Subtype.ext rfl))

/-- All actual ordered geometric roots are in genuine global bijection
with unlabelled physical star records and their ACTUAL Window fibres. -/
def actualRootedWindowEquiv : OrderedRoot B hc l beta r W≃UnlabelledWindow B hc l beta r W where
  toFun:=toUnlabelled B hc l beta
  invFun:=fromUnlabelled B hc l beta
  left_inv:=fromUnlabelled_toUnlabelled B hc l beta
  right_inv:=toUnlabelled_fromUnlabelled B hc l beta

end WP.V5.RootedWindows
