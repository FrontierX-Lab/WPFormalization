import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalFrickePlanarCut
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SmallPhysicalCapFibre
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Local.RawRootedFibre.SourceLabels

/-! The physical unscreened root fibres indexed by the same finite
original one-waist WP catalogue as the subcritical cap intensity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.WordGraphBorel WP.V5.Local.Statements WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LiteralCutTransplant
open WP.V5.RawFibre WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

local notation "SLπ" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "SLarea" => WP.Geometry.HyperbolicModel.OrbitSurface.area

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B₀" => A.model g n X
local notation "Γ₀" => SB.group g n hs X
local notation "l₀" => CoherentLift.chosenWPLift W0 g n hs X
local instance : DiscreteTopology (l₀).group := CoherentLift.source_lift_discrete (B₀).surface l₀
local instance : IsCancelSMul (l₀).group ℍ := CoherentLift.source_lift_free (B₀).surface l₀

/-- The actual finite window selected by the physical one-waist cut. -/
abbrev OriginalPlanarCapWindow (j : ℕ) (L : ℝ) :=
  {σ : Window B₀ 1 L // planarClass (j+2)
    (descriptor B₀ (hc g n X) l₀ (sourceCuspEquivAtWPLift W0 g n hs X) σ)}

/-- The entire physical interior used for count domination, before any
compactness or depth test. -/
def originalPlanarCapFibre (j : ℕ) (L : ℝ)
    (s : OriginalPlanarCapWindow A hc W0 hs X j L) : Set (OrbitSurface Γ₀) :=
  liftHomeomorph Γ₀ l₀ '' nativeCapInteriorAtArea (l₀).group
    (nativeTuple B₀ (hc g n X) l₀ s.val 0) (ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))

theorem isOpen_originalPlanarCapFibre (j : ℕ) (L : ℝ)
    (s : OriginalPlanarCapWindow A hc W0 hs X j L) :
    IsOpen (originalPlanarCapFibre A hc W0 hs X j L s) :=
  (liftHomeomorph Γ₀ l₀).isOpenMap _ (isOpen_nativeCapInteriorAtArea _ _ _)

/-- Each actual fixed-type cap fibre is bounded by the physical cap area
on the same closed source, once the total area exceeds two such caps. -/
theorem originalPlanarCapFibre_area_le (C : QuotientClassicalGeometry)
    (j : ℕ) (L : ℝ) (s : OriginalPlanarCapWindow A hc W0 hs X j L)
    (hA : 2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area Γ₀ univ) :
    area Γ₀ (originalPlanarCapFibre A hc W0 hs X j L s) ≤
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
  let e := liftHomeomorph Γ₀ l₀
  have hMP := liftForward_measurePreserving Γ₀ l₀ (C.geometry Γ₀)
  have hEmb : MeasurableEmbedding (liftForward Γ₀ l₀) :=
    e.toMeasurableEquiv.measurableEmbedding
  let F := nativeCapInteriorAtArea (l₀).group (nativeTuple B₀ (hc g n X) l₀ s.val 0)
    (ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))
  change area Γ₀ (liftForward Γ₀ l₀ '' F) ≤ _
  rw [← hMP.map_eq,hEmb.map_apply,(liftForward_bijective Γ₀ l₀).injective.preimage_image]
  apply nativeCapInteriorAtArea_measure_le
  · exact nativeTuple_simple B₀ (hc g n X) l₀ s.val 0
  · rwa [← actual_lift_total_area Γ₀ l₀,two_mul] at hA

/-- The same rooted native cap gives the matching original physical window
and the root belongs to its actual open fibre. -/
theorem original_wp_cap_mem_planar_fibre
    (a : NativeAxialPrimitive Γ₀) (z : ℍ) (hz : z ∉ translatedAxis Γ₀ a.val)
    (hSimple : hasSimpleWaistTrace Γ₀ a.val) (j : ℕ) (L : ℝ)
    (hL : pslWaistLength a.val ≤ L)
    (hArea : waistOpenSideArea Γ₀ a.val z = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))
    (hC : let p : WaistSideRoot := ⟨((Γ₀,a.val),z), a.property.1.1, a.property.2, hz⟩
      hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
        ¬ hasAtLeastCuspClasses (waistSideGroup p) (j+3)) :
    ∃ s : OriginalPlanarCapWindow A hc W0 hs X j L,
      nativeTuple B₀ (hc g n X) l₀ s.val 0 = nativeAxialClass Γ₀ l₀ a ∧
      projection Γ₀ z ∈ originalPlanarCapFibre A hc W0 hs X j L s := by
  obtain ⟨σ,hSame,hPlanar⟩ := original_wp_cap_planar_window A hc W0 hs X a z hz hSimple j L hL hArea hC
  change nativeTuple B₀ (hc g n X) l₀ σ 0 = nativeAxialClass Γ₀ l₀ a at hSame
  refine ⟨⟨σ,hPlanar⟩,hSame,?_⟩
  let c := nativeAxialClass Γ₀ l₀ a
  have ht : Classes.trace (l₀).group c = SLπ (l₀).group '' axisSet a.val :=
    nativeAxialClass_trace Γ₀ l₀ a
  have hNo : SLπ (l₀).group z ∉ Classes.trace (l₀).group c :=
    (projection_avoids_original_trace_iff Γ₀ l₀ a.val c ht z).mpr hz
  have hPA : area Γ₀ (waistOpenSide Γ₀ a.val z) = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) :=
    (waistOpenSideArea_eq_area Γ₀ l₀ a.val a.property.1.1 a.property.2 z).symm.trans hArea
  have hA : SLarea (l₀).group (connectedComponentIn (Classes.trace (l₀).group c)ᶜ
      (SLπ (l₀).group z)) = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) :=
    (original_waist_open_side_area Γ₀ l₀ a.val c ht z hNo).symm.trans hPA
  refine ⟨SLπ (l₀).group z,?_,rfl⟩
  change SLπ (l₀).group z ∈ nativeCapInteriorAtArea (l₀).group
    (nativeTuple B₀ (hc g n X) l₀ σ 0) _
  rw [hSame]
  exact mem_iUnion.mpr ⟨⟨SLπ (l₀).group z,hNo,hA⟩,mem_connectedComponentIn hNo⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
