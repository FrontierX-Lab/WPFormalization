import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFibreArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPhysicalCapDepthFibreExact
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeRoot
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalStarOffScreen

/-! The native root's marking and truncation are read from the same
original planar cut piece and projected physical omission fibre. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LiteralCutTransplant WP.V5.RawFibre
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B₀" => A.model g n X
local notation "Γ₀" => SB.group g n hs X
local notation "l₀" => CoherentLift.chosenWPLift W g n hs X
local notation "β" => sourceCuspEquivAtWPLift W g n hs X
open scoped Classical in
local instance : DiscreteTopology (l₀).group := CoherentLift.source_lift_discrete (B₀).surface l₀
open scoped Classical in
local instance : IsCancelSMul (l₀).group ℍ := CoherentLift.source_lift_free (B₀).surface l₀

set_option maxHeartbeats 1500000 in
-- The same cut component must agree with the physical screen and the cusp depth test.
open scoped Classical in
/-- For a genuinely catalogued planar waist, there is a single original
cut piece whose intrinsic mask applies to all its open roots. The depth
condition is decided on the actual surface's projected omission set. -/
theorem actual_planar_cap_screen_fibre_readout
    (hg : 2 ≤ g) (j : ℕ) (L : ℝ) (s : OriginalPlanarCapWindow A hc W hs X j L)
    (hA : 2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area Γ₀ univ)
    {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
    {Z : Set (Fin k)} (σ : Set (TotalModuli R Z)) (t : ℝ) :
    let D := descriptor B₀ (hc g n X) l₀ β s.val
    let c := nativeTuple B₀ (hc g n X) l₀ s.val 0
    ∃ i : Fin D.components, D.genus i = 0 ∧ (∀ i', D.genus i' = 0 → i' = i) ∧
      ∀ z : ℍ, projection Γ₀ z ∈ originalPlanarCapFibre A hc W hs X j L s →
        ((∃ (a : NativeAxialPrimitive Γ₀) (hz : z ∉ translatedAxis Γ₀ a.val),
          let p : WaistSideRoot := ⟨((Γ₀,a.val),z),a.property.1.1,a.property.2,hz⟩
          c = nativeAxialClass Γ₀ l₀ a ∧
            groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧ ¬waistSideDeepCusp p t) ↔
          physicalOffIntrinsicFrickeScreen R σ
            (piece B₀ (hc g n X) l₀ β s.val i).model.surface = 0 ∧
            projection Γ₀ z ∉ originalPlanarCapDepthFibre Γ₀ l₀ c j t) := by
  let D := descriptor B₀ (hc g n X) l₀ β s.val
  let c := nativeTuple B₀ (hc g n X) l₀ s.val 0
  have hLabel : ∃! lab : PlanarLabelBlocks n 1 (fun _ => j+2),
      Nonempty (D.Isomorphism (generalPlanarStarCut g n 1 (fun _ => j+2) lab)) :=
    actual_planar_waist_unique_star_label hg hc W hs L X s.val s.property
  obtain ⟨lab,⟨E⟩,_⟩ := hLabel
  let cap : Fin 2 := 1
  let i := E.vertexEquiv.symm cap
  have hI : D.genus i = 0 := by
    rw [← E.genus_eq i, E.vertexEquiv.apply_symm_apply]
    rfl
  have hUnique (i' : Fin D.components) (hI' : D.genus i' = 0) : i' = i := by
    have hStar := (E.genus_eq i').trans hI'
    change (if (E.vertexEquiv i' : Fin 2) = (0 : Fin 2) then g else 0) = 0 at hStar
    have hNonzero : E.vertexEquiv i' ≠ (0 : Fin 2) := by
      intro h
      rw [ite_eq_left h] at hStar
      omega
    have hCap : E.vertexEquiv i' = cap := by
      apply Fin.ext
      have hFin : (E.vertexEquiv i').val < 2 := (E.vertexEquiv i').isLt
      have hPos : (E.vertexEquiv i').val ≠ 0 := fun h => hNonzero (Fin.ext h)
      change (E.vertexEquiv i').val = 1
      omega
    exact E.vertexEquiv.injective (hCap.trans (E.vertexEquiv.apply_symm_apply cap).symm)
  refine ⟨i,hI,hUnique,?_⟩
  intro z hzInside
  have hBig : ENNReal.ofReal (2*Real.pi*((j : ℝ) + 1)) + ENNReal.ofReal (2*Real.pi*((j : ℝ) + 1)) <
      area Γ₀ univ := by
    rwa [← two_mul]
  have hMatch (a : NativeAxialPrimitive Γ₀) (ha : c = nativeAxialClass Γ₀ l₀ a)
      (hz : z ∉ translatedAxis Γ₀ a.val) :
      let p : WaistSideRoot := ⟨((Γ₀,a.val),z),a.property.1.1,a.property.2,hz⟩
      (groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ↔
          physicalOffIntrinsicFrickeScreen R σ
            (piece B₀ (hc g n X) l₀ β s.val i).model.surface = 0) ∧
        (waistSideDeepCusp p t ↔ projection Γ₀ z ∈ originalPlanarCapDepthFibre Γ₀ l₀ c j t) := by
    obtain ⟨hz',hSimple,_,hCusps,hArea⟩ :=
      original_planar_cap_fibre_yields_native_root A hc W hs X j L s hA a ha.symm z hzInside
    obtain ⟨i',hI',_,hShape⟩ :=
      actual_original_cut_mask_at_planar_root A hc W hs X R σ a z hz hSimple j hArea hCusps s.val ha
    change D.genus i' = 0 at hI'
    have hIndex := hUnique i' hI'
    change physicalOffIntrinsicFrickeScreen R σ
      (piece B₀ (hc g n X) l₀ β s.val i').model.surface = _ at hShape
    rw [hIndex] at hShape
    refine ⟨?_,?_⟩
    · rw [hShape]
      by_cases hGood : groupInIntrinsicFrickeScreen R Z σ
          (waistSideGroup (⟨((Γ₀,a.val),z),a.property.1.1,a.property.2,hz⟩ : WaistSideRoot))
      · simp only [hGood,ite_true]
      · simp only [hGood,ite_false,one_ne_zero]
    · rw [ha]
      exact original_cap_root_depth_iff_projected_omission Γ₀ l₀ a z hz hSimple
        j hBig hArea hCusps t
  constructor
  · rintro ⟨a,hz,ha,hFr,hDepth⟩
    obtain ⟨hMask,hDepthMask⟩ := hMatch a ha hz
    exact ⟨hMask.mp hFr,fun h => hDepth (hDepthMask.mpr h)⟩
  · rintro ⟨hMask,hNotDepth⟩
    obtain ⟨a,ha⟩ := nativeAxialClass_surjective Γ₀ l₀ c
    obtain ⟨hz,_,_,_,_⟩ :=
      original_planar_cap_fibre_yields_native_root A hc W hs X j L s hA a ha z hzInside
    obtain ⟨hFr,hDepth⟩ := hMatch a ha.symm hz
    exact ⟨a,hz,ha.symm,hFr.mpr hMask,fun h => hNotDepth (hDepth.mp h)⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
