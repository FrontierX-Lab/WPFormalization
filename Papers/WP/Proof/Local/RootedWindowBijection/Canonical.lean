import Papers.WP.Proof.Local.RootedWindowBijection.RootTransport
import Papers.WP.Proof.Local.ActualWindowRecords.RootCovariance

/-! Actual rooted ordered cuts canonicalize to an unlabelled physical
catalogue and THE SAME actual root, without any fibre/result field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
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
local instance canonDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance canonFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {r:ℕ} {W:ℝ}

theorem window_catalogue_simple (s:Window B r W) :
    ∀gamma∈windowCatalogue B s,SimpleTrace B gamma := by
  intro gamma hg
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hg
  exact s.property.2.1 i

theorem window_catalogue_disjoint (s:Window B r W) :
    ∀gamma∈windowCatalogue B s,∀delta∈windowCatalogue B s,gamma≠delta→
      Disjoint (B.curves.trace gamma) (B.curves.trace delta) := by
  intro gamma hg delta hd hne
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hg
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hd
  exact s.property.2.2.1 i j (fun he=>hne (congrArg s.val he))

theorem window_catalogue_short (s:Window B r W) :
    windowCatalogue B s⊆B.curves.short W := by
  intro gamma hg
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hg
  exact (B.curves.mem_short _ _).mpr (s.property.2.2.2 i)

theorem canonicalCutEq (s:Window B r W) :
    MarkedCut.orderedCut l.group (nativeTuple B hc l s)=
      MarkedCut.orderedCut l.group (nativeEdges B hc l (windowCatalogue B s)) :=
  (window_native_cut B hc l s).trans (catalogue_native_cut B hc l (windowCatalogue B s)).symm

variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)

/-- This is the original actual ordered Window and its actual marked root,
restricted only to genuine all-edge incidence. No bound or statistic field. -/
abbrev OrderedRoot (r:ℕ) (W:ℝ) := Σs:Window B r W,
  {c:Fin (descriptor B hc l beta s).components //
    ∀e:Fin r,∃b:Fin 2,(descriptor B hc l beta s).edgeVertex (e,b)=c}

def canonicalRoot (s:Window B r W) (c:Fin (descriptor B hc l beta s).components) :
    Fin (recordDescriptor B hc l (windowCatalogue B s) (window_catalogue_simple B s)
      (window_catalogue_disjoint B s) beta).components :=
  rootEquiv B hc l (nativeTuple B hc l s) (nativeTuple_injective B hc l s)
    (nativeTuple_simple B hc l s) (nativeTuple_disjoint B hc l s)
    (nativeEdges B hc l (windowCatalogue B s)) (nativeEdges_injective B hc l (windowCatalogue B s))
    (nativeEdges_simple B hc l (windowCatalogue B s) (window_catalogue_simple B s))
    (nativeEdges_disjoint B hc l (windowCatalogue B s) (window_catalogue_disjoint B s)) beta
    (canonicalCutEq B hc l s) c

def canonicalRecord (a:OrderedRoot B hc l beta r W) : StarRecord B hc l beta where
  catalogue:=windowCatalogue B a.1
  simple:=window_catalogue_simple B a.1
  disjoint:=window_catalogue_disjoint B a.1
  root:=canonicalRoot B hc l beta a.1 a.2.val
  allIncident:=(all_incident_rootEquiv B hc l
    (nativeTuple B hc l a.1) (nativeTuple_injective B hc l a.1)
    (nativeTuple_simple B hc l a.1) (nativeTuple_disjoint B hc l a.1)
    (nativeEdges B hc l (windowCatalogue B a.1)) (nativeEdges_injective B hc l (windowCatalogue B a.1))
    (nativeEdges_simple B hc l (windowCatalogue B a.1) (window_catalogue_simple B a.1))
    (nativeEdges_disjoint B hc l (windowCatalogue B a.1) (window_catalogue_disjoint B a.1)) beta
    (canonicalCutEq B hc l a.1) a.2.val).mp a.2.property

/-- Independently specified true records and actual equality fibres.
Neither side is defined to be the range of the other. -/
abbrev UnlabelledWindow (r:ℕ) (W:ℝ) := Σq:StarRecord B hc l beta,
  {s:Window B r W // windowCatalogue B s=q.catalogue}

def toUnlabelled (a:OrderedRoot B hc l beta r W) : UnlabelledWindow B hc l beta r W :=
  ⟨canonicalRecord B hc l beta a,⟨a.1,rfl⟩⟩

def fromUnlabelled (a:UnlabelledWindow B hc l beta r W) : OrderedRoot B hc l beta r W :=
  ⟨a.2.val,⟨windowRootOverRecord B hc l beta a.1 a.2.val a.2.property,
    actual_window_root_allIncident B hc l beta a.1 a.2.val a.2.property⟩⟩

end WP.V5.RootedWindows
