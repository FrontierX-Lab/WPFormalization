import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeRoot
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalDeepCuspReadout
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SmallPhysicalCapFibre
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IsometricWaistTransport

/-! A given true planar cap contributes a single depth-omitted area fibre
for its original unoriented waist, independently of the lifted root. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Classical MatrixGroups UpperHalfPlane ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WordGraphBorel WP.V5.Local.WindowGroup
open WP.V5.Local.BasedCarrier WP.V5.Local.Joint WP.V5.Local.BorderedSource WP.V5.Local.AreaRootedClasses
open WP.V5.Stage1 WP.V5.Stage1.LiteralCutTransplant WP.V5.ActualCutFibre WP.V5.Stage1.NativeQuotient
open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut

local notation "SLπ" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "SLarea" => WP.Geometry.HyperbolicModel.OrbitSurface.area

/-- Changing the primitive representative or the root lift for the same
small cap leaves its actual deep-cusp fibre unchanged in the ambient
quotient. The same relative deck element transports the depth test. -/
theorem original_small_cap_deep_root_in_same_fibre
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : NativeAxialPrimitive Γ) (z w : ℍ)
    (hz : z ∉ translatedAxis Γ a.val) (hw : w ∉ translatedAxis Γ b.val)
    (hClass : nativeAxialClass Γ l a = nativeAxialClass Γ l b)
    (hs : hasSimpleWaistTrace Γ a.val) (A : ℝ≥0∞)
    (hAz : waistOpenSideArea Γ a.val z = A) (hAw : waistOpenSideArea Γ b.val w = A)
    (hBig : A+A < area Γ univ) (t : ℝ)
    (hD : waistSideDeepCusp (⟨((Γ,a.val),z),a.property.1.1,a.property.2,hz⟩ : WaistSideRoot) t) :
    let p : WaistSideRoot := ⟨((Γ,b.val),w),b.property.1.1,b.property.2,hw⟩
    projection Γ z ∈ projection Γ '' {x ∈ waistLiftSide p | groupDeepCusp (waistSideGroup p) x t} := by
  dsimp only
  let p : WaistSideRoot := ⟨((Γ,a.val),z),a.property.1.1,a.property.2,hz⟩
  let q : WaistSideRoot := ⟨((Γ,b.val),w),b.property.1.1,b.property.2,hw⟩
  let c := nativeAxialClass Γ l a
  let F : Finset (Classes.Primitive l.group) := {c}
  have hTrace (u : NativeAxialPrimitive Γ) (hu : c = nativeAxialClass Γ l u) :
      Classes.trace l.group c = SLπ l.group '' axisSet u.val := by
    rw [hu]
    exact nativeAxialClass_trace Γ l u
  have hTC : cutTrace l.group F = Classes.trace l.group c := by ext x; simp [F,cutTrace]
  have hOpen (u : NativeAxialPrimitive Γ) (hu : c = nativeAxialClass Γ l u) :
      cutOpen l.group F = (translatedAxis Γ u.val)ᶜ := by
    ext x
    change SLπ l.group x ∉ cutTrace l.group F ↔ x ∉ translatedAxis Γ u.val
    rw [hTC]
    exact projection_avoids_original_trace_iff Γ l u.val c (hTrace u hu) x
  have hzO : z ∈ cutOpen l.group F := (hOpen a rfl).symm ▸ hz
  have hwO : w ∈ cutOpen l.group F := (hOpen b hClass).symm ▸ hw
  have hzπ : SLπ l.group z ∉ Classes.trace l.group c := by
    rw [←hTC]
    exact hzO
  have hwπ : SLπ l.group w ∉ Classes.trace l.group c := by
    rw [←hTC]
    exact hwO
  have hSimpleC := (nativeAxialClass_simple_iff Γ l a).mp hs
  have hSimpleB : hasSimpleWaistTrace Γ b.val :=
    (nativeAxialClass_simple_iff Γ l b).mpr (hClass ▸ hSimpleC)
  have hArea (u : NativeAxialPrimitive Γ) (hu : c = nativeAxialClass Γ l u)
      (hS : hasSimpleWaistTrace Γ u.val) (x : ℍ) (hx : SLπ l.group x ∉ Classes.trace l.group c)
      (hAx : waistOpenSideArea Γ u.val x = A) :
      SLarea l.group (connectedComponentIn (Classes.trace l.group c)ᶜ (SLπ l.group x)) = A := by
    rw [←original_waist_open_side_area Γ l u.val c (hTrace u hu) x hx,
      ←waistOpenSideArea_eq_area Γ l u.val u.property.1.1 u.property.2]
    exact hAx
  have hBigSL : A+A < SLarea l.group univ := by
    rw [actual_lift_total_area]
    exact hBig
  have hSame := native_small_cap_sides_eq l.group c hSimpleC A hBigSL (SLπ l.group z) (SLπ l.group w) hzπ hwπ
    (hArea a rfl hs z hzπ hAz) (hArea b hClass hSimpleB w hwπ hAw)
  have hzComp : SLπ l.group z ∈ connectedComponentIn (Classes.trace l.group c)ᶜ (SLπ l.group w) :=
    hSame ▸ mem_connectedComponentIn hzπ
  have hMeet : SLπ l.group z ∈ ambientComponentImage l.group F w := by
    apply (GlobalFactory.ambient_image_component l.group F w hwO ⟨SLπ l.group z,hzO⟩).mpr
    rw [ConnectedComponents.coe_eq_coe']
    rw [←hTC] at hzComp
    change SLπ l.group z ∈ connectedComponentIn (GlobalFactory.complement l.group F) (SLπ l.group w) at hzComp
    rw [connectedComponentIn_eq_image (show SLπ l.group w ∈ GlobalFactory.complement l.group F from hwO)] at hzComp
    obtain ⟨x,hx,he⟩ := hzComp
    exact (Subtype.ext he : x = ⟨SLπ l.group z,hzO⟩) ▸ hx
  obtain ⟨u,hu,huπ⟩ := hMeet
  obtain ⟨d,hdz⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group z u).mp huπ.symm
  have hComp : cutComponent l.group F (d • z) = cutComponent l.group F w := by
    rw [hdz]
    exact (cutComponent_eq_of_mem l.group F w u hu).symm
  have hGroup : cutSurface Γ l F (d • z) = cutSurface Γ l F w := by
    unfold cutSurface cutStabilizer pieceStabilizer
    rw [hComp]
  have hGrpZ : cutSurface Γ l F z = waistSideGroup p :=
    actual_singleton_cutSurface_eq_waistSide p l c (hTrace a rfl)
  have hGrpW : cutSurface Γ l F w = waistSideGroup q :=
    actual_singleton_cutSurface_eq_waistSide q l c (hTrace b hClass)
  have hDeck := actual_cutSurface_translated_group Γ l F z hzO d
  rw [hGroup,hGrpZ,hGrpW] at hDeck
  let E := pslToIsometryHom (l.equivalence d : PSL2)
  have hE : IsometricDeckConjugacy (waistSideGroup p) (waistSideGroup q) E :=
    actual_isometric_deck_conjugacy_of_psl _ _ _ hDeck
  have hEz : E z = d • z := by
    change (l.equivalence d : PSL2) • z = (d : SL(2, ℝ)) • z
    exact CoherentLift.lift_action (Deck Γ) l d z
  have hwSide : cutComponent l.group F w = waistLiftSide q := by
    change connectedComponentIn (cutOpen l.group F) w = connectedComponentIn (translatedAxis Γ b.val)ᶜ w
    rw [hOpen b hClass]
  refine ⟨E z,⟨?_,(groupDeepCusp_isometricDeckConjugacy_iff hE z t).mpr hD⟩,?_⟩
  · rw [hEz,hdz,←hwSide]
    exact hu
  · change projection Γ ((l.equivalence d : PSL2) • z) = _
    exact projection_smul Γ (l.equivalence d) z

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
