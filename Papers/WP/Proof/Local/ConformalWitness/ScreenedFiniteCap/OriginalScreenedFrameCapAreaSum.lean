import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFrameCensus
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalScreenedCapFibreReadout
import Papers.WP.Proof.Local.Joint.FrameBase

/-! Exact area-root integration of the actual finite marked screen. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LiteralCutTransplant WP.V5.RawFibre
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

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
-- The root integral compares the original marked fibres and their areas.
open scoped Classical in
/-- The fixed-source census integrates each original marked planar waist
with its exact physical retained area and the original full area denominator. -/
theorem original_screened_frame_census_integral_eq_cap_shape_sum
    (hg : 2 ≤ g) (j : ℕ) (d L t : ℝ) (ht : 0 ≤ t)
    (hA : 2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area Γ₀ univ)
    {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
    {Z : Set (Fin k)} (σ : Set (TotalModuli R Z)) :
    let V := OriginalPlanarCapWindow A hc W hs X j L
    let D (s : V) := descriptor B₀ (hc g n X) l₀ β s.val
    let areaKept := ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) -
      ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t))
    ∃ i : (s : V) → Fin (D s).components, (∀ s, (D s).genus (i s) = 0) ∧
      (∀ (s : V) (i' : Fin (D s).components), (D s).genus i' = 0 → i' = i s) ∧
      (∫⁻ f, originalScreenedFrameCapCensus A hc W hs X R σ j d L t f ∂normalizedFrameMeasure Γ₀) =
        (area Γ₀ univ)⁻¹ * (areaKept * ∑ s : V,
          if d ≤ (B₀).curves.length (s.val.val 0) ∧
            physicalOffIntrinsicFrickeScreen R σ
              (piece B₀ (hc g n X) l₀ β s.val (i s)).model.surface = 0
          then (1 : ℝ≥0∞) else 0) := by
  let V := OriginalPlanarCapWindow A hc W hs X j L
  let areaCap := ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1))
  let areaTail := ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t))
  let c (s : V) := nativeTuple B₀ (hc g n X) l₀ s.val 0
  let U (s : V) := originalPlanarCapFibre A hc W hs X j L s
  let O (s : V) := originalPlanarCapDepthFibre Γ₀ l₀ (c s) j t
  let K (s : V) := U s \ O s
  let areaKeep := areaCap - areaTail
  choose i hGenus hUnique hScreen using fun s : V =>
    actual_planar_cap_screen_fibre_readout A hc W hs X hg j L s hA R σ t
  let mark (s : V) : Prop := d ≤ (B₀).curves.length (s.val.val 0) ∧
    physicalOffIntrinsicFrickeScreen R σ (piece B₀ (hc g n X) l₀ β s.val (i s)).model.surface = 0
  let test (s : V) (q : OrbitSurface Γ₀) : ℝ≥0∞ :=
    if mark s then (K s).indicator (fun _ => 1) q else 0
  have hA' : areaCap + areaCap < area Γ₀ univ := by
    rwa [← two_mul]
  have hU (s : V) : MeasurableSet (U s) :=
    (isOpen_originalPlanarCapFibre A hc W hs X j L s).measurableSet
  have hO (s : V) : MeasurableSet (O s) :=
    (isOpen_original_planar_cap_depth_fibre Γ₀ l₀ (c s) j hA' t).measurableSet
  have hTest (s : V) : Measurable (test s) := by
    unfold test
    split_ifs
    · exact measurable_const.indicator ((hU s).diff (hO s))
    · exact measurable_const
  have hAreaU (s : V) : area Γ₀ (U s) = areaCap :=
    original_planar_cap_fibre_area_eq_native A hc W hs X j L s hA
  have hAreaO (s : V) : area Γ₀ (O s) = areaTail := by
    obtain ⟨q,hq⟩ : (U s).Nonempty := by
      by_contra h
      have hn := hAreaU s
      rw [not_nonempty_iff_eq_empty.mp h,measure_empty] at hn
      exact (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < 2 * Real.pi * ((j : ℝ) + 1)))
        hn.symm
    obtain ⟨z,rfl⟩ := projection_surjective Γ₀ q
    obtain ⟨a,ha⟩ := nativeAxialClass_surjective Γ₀ l₀ (c s)
    obtain ⟨hz,hSimple,_,hCusps,hArea⟩ :=
      original_planar_cap_fibre_yields_native_root A hc W hs X j L s hA a ha z hq
    change area Γ₀ (originalPlanarCapDepthFibre Γ₀ l₀ (c s) j t) = _
    rw [← ha]
    exact original_planar_cap_depth_fibre_area_eq Γ₀ l₀ a z hz hSimple j hA'
      (CoherentLift.source_lift_finite_area (B₀).surface (hc g n X) l₀) hArea hCusps t ht
  have hSubset (s : V) : O s ⊆ U s := by
    rintro q ⟨a,z,hz,ha,hs',hArea,hC,_,rfl⟩
    have hLen : pslWaistLength a.val ≤ L := by
      rw [← nativeAxialClass_length Γ₀ l₀ a, ha]
      change Classes.length (l₀).group
        (CoherentLift.primitiveEquiv (B₀).surface (hc g n X) (B₀).curves l₀ (s.val.val 0)) ≤ L
      rw [CoherentLift.primitiveEquiv_length]
      exact s.val.property.2.2.2 0
    obtain ⟨s',hSame,hMem⟩ :=
      original_wp_cap_mem_planar_fibre A hc W hs X a z hz hs' j L hLen hArea hC
    suffices hEq : s' = s from hEq ▸ hMem
    apply Subtype.ext
    apply Subtype.ext
    funext k
    rw [Fin.eq_zero k]
    exact (CoherentLift.primitiveEquiv (B₀).surface (hc g n X) (B₀).curves l₀).injective
      (hSame.trans ha)
  have hAreaK (s : V) : area Γ₀ (K s) = areaKeep := by
    change area Γ₀ (U s \ O s) = _
    rw [measure_sdiff (hSubset s) (hO s).nullMeasurableSet
        ((hAreaO s).trans_ne ENNReal.ofReal_ne_top),
      hAreaU, hAreaO]
  let accepts (p : WaistSideRoot) :=
    groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧ ¬waistSideDeepCusp p t
  have hFrame (f : FrameBundle Γ₀) :
      originalScreenedFrameCapCensus A hc W hs X R σ j d L t f =
        ∑ s : V, test s (frameBase Γ₀ f) := by
    let x : ℍ := Quotient.out f • UpperHalfPlane.I
    have hRep : frameProjection Γ₀ (Quotient.out f) = f := Quotient.out_eq f
    have hBase : frameBase Γ₀ f = projection Γ₀ x :=
      (congrArg (frameBase Γ₀) hRep).symm.trans (frameBase_projection Γ₀ (Quotient.out f))
    rw [hBase]
    unfold originalScreenedFrameCapCensus
    change (Fintype.card (OriginalAcceptedPlanarCapWindow A hc W hs X accepts j d L x) : ℝ≥0∞) = _
    rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    let rootSelected : Prop := d ≤ (B₀).curves.length (s.val.val 0) ∧
      projection Γ₀ x ∈ U s ∧
      ∃ (a : NativeAxialPrimitive Γ₀) (hx : x ∉ translatedAxis Γ₀ a.val),
        c s = nativeAxialClass Γ₀ l₀ a ∧ accepts ⟨((Γ₀,a.val),x),a.property.1.1,a.property.2,hx⟩
    have hSelected : rootSelected ↔ mark s ∧ projection Γ₀ x ∈ K s := by
      constructor
      · rintro ⟨hLen,hU₀,hAccept⟩
        obtain ⟨hMask,hNoTail⟩ := (hScreen s x hU₀).mp hAccept
        exact ⟨⟨hLen,hMask⟩, ⟨hU₀,hNoTail⟩⟩
      · rintro ⟨⟨hLen,hMask⟩,hU₀,hNoTail⟩
        exact ⟨hLen,hU₀,(hScreen s x hU₀).mpr ⟨hMask,hNoTail⟩⟩
    simp only [Nat.cast_one]
    change (if rootSelected then (1 : ℝ≥0∞) else 0) = _
    simp only [hSelected,test,Set.indicator_apply]
    by_cases hM : mark s <;> simp [hM]
  refine ⟨i,hGenus,hUnique,?_⟩
  have hMeas : Measurable (fun q : OrbitSurface Γ₀ => ∑ s : V, test s q) :=
    Finset.measurable_sum _ (fun s _ => hTest s)
  have hRead : (∫⁻ f, originalScreenedFrameCapCensus A hc W hs X R σ j d L t f
      ∂normalizedFrameMeasure Γ₀) =
      ∫⁻ q, (∑ s : V, test s q) ∂WP.V5.Local.Representation.areaRootLaw Γ₀ := by
    rw [← frameBase_map_normalized,lintegral_map hMeas (measurable_frameBase Γ₀)]
    exact lintegral_congr hFrame
  rw [hRead,WP.V5.Local.Representation.areaRootLaw,lintegral_smul_measure,smul_eq_mul,
    lintegral_finsetSum _ (fun s _ => hTest s)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change _ = areaKeep * (if mark s then (1 : ℝ≥0∞) else 0)
  unfold test
  by_cases hM : mark s
  · simp only [hM,ite_true,mul_one]
    rw [lintegral_indicator_fun_one ((hU s).diff (hO s)),hAreaK]
  · simp [hM]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
