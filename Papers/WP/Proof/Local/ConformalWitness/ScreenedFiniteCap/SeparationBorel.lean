import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponentArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistSideStabilizer
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover

/-! A simple waist separates in the literal quotient exactly when the
other open side contains a point of a fixed countable dense set upstairs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set MeasureTheory Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Local.AxisIntersection WP.V5.Local.ConformalWitness.CompactTopology
open WP.V5.Stage1 WP.V5.Local.ParabolicCut WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- The actual complement has a second side in the same physical quotient. -/
def waistSeparates (p : WaistSideRoot) : Prop :=
  ∃ y : ℍ, y ∉ translatedAxis p.val.1.1 p.val.1.2 ∧
    ¬sameWaistSide p.val.1.1 p.val.1.2 p.val.2 y

theorem projection_mem_trace_iff (Γ : SurfaceGroup) (a : PSL2) (z : ℍ) :
    projection Γ z ∈ projection Γ '' axisSet a ↔ z ∈ translatedAxis Γ a := by
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨g, hg⟩ := (projection_eq_iff Γ w z).mp he
    exact mem_iUnion.mpr ⟨g, w, hw, hg⟩
  · intro hz
    obtain ⟨g, w, hw, rfl⟩ := mem_iUnion.mp hz
    exact ⟨w, hw, (projection_smul Γ g w).symm⟩

theorem isCompact_native_waist_trace (Γ : SurfaceGroup) (a : PSL2)
    (ha : a ∈ Γ.val.group) (hAx : IsAxial a) :
    IsCompact (projection Γ '' axisSet a) := by
  obtain ⟨f, hf, P, hP, ht⟩ := hAx
  rw [axisSet_eq_range _ _ hf _ hP ht]
  let b : Deck Γ := ⟨a, ha⟩
  have hEq : projection Γ '' range f =
      (projection Γ ∘ f) '' Icc 0 P := by
    ext w
    constructor
    · rintro ⟨z, ⟨t, rfl⟩, rfl⟩
      let s := toIcoMod hP 0 t
      let n := toIcoDiv hP 0 t
      have hs := toIcoMod_mem_Ico' hP t
      refine ⟨s, ⟨hs.1, hs.2.le⟩, ?_⟩
      have he : f t = a ^ n • f s := by
        rw [psl_zpow_smul_axis a f P ht]
        congr 1
        simpa only [n, s, zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hP 0 t).symm
      change projection Γ (f s) = projection Γ (f t)
      rw [he]
      exact (projection_smul Γ (b ^ n) (f s)).symm
    · rintro ⟨t, _, rfl⟩
      exact ⟨f t, mem_range_self _, rfl⟩
  rw [hEq]
  exact isCompact_Icc.image ((continuous_projection Γ).comp hf.continuous)

/-- The genuine lifted side is open even when the axial element does not
represent a simple primitive. -/
theorem isOpen_waistLiftSide (p : WaistSideRoot) : IsOpen (waistLiftSide p) := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let : T2Space (OrbitSurface Γ) := native_t2Space Γ
  have hEq : translatedAxis Γ a = projection Γ ⁻¹' (projection Γ '' axisSet a) :=
    Set.ext fun z => (projection_mem_trace_iff Γ a z).symm
  apply IsOpen.connectedComponentIn
  rw [hEq, ← preimage_compl]
  exact (isCompact_native_waist_trace Γ a p.property.1 p.property.2.1).isClosed.isOpen_compl.preimage
    (continuous_projection Γ)

private theorem isOpen_other_waist_lifts (p : WaistSideRoot) :
    IsOpen {y : ℍ | y ∉ translatedAxis p.val.1.1 p.val.1.2 ∧
      ¬sameWaistSide p.val.1.1 p.val.1.2 p.val.2 y} := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let T := projection Γ '' axisSet a
  let U := (translatedAxis Γ a)ᶜ
  let : T2Space (OrbitSurface Γ) := native_t2Space Γ
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  have hU : IsOpen U := by
    have hEq : translatedAxis Γ a = projection Γ ⁻¹' T :=
      Set.ext fun z => (projection_mem_trace_iff Γ a z).symm
    change IsOpen (translatedAxis Γ a)ᶜ
    rw [hEq, ← preimage_compl]
    exact (isCompact_native_waist_trace Γ a p.property.1 p.property.2.1).isClosed.isOpen_compl.preimage
      (continuous_projection Γ)
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hy, hyS⟩
  let N := connectedComponentIn U y
  have hyN : y ∈ N := mem_connectedComponentIn hy
  apply Filter.mem_of_superset ((hU.connectedComponentIn (x := y)).mem_nhds hyN)
  intro z hz
  refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
  rintro ⟨g, hg, hzS⟩
  let b : Deck Γ := ⟨g, hg⟩
  have hGU : (fun v : ℍ => g • v) '' N ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩ hwCut
    have hEq : projection Γ (g • w) = projection Γ w := projection_smul Γ b w
    have hwT := (projection_mem_trace_iff Γ a (g • w)).mpr hwCut
    rw [hEq] at hwT
    exact (connectedComponentIn_subset _ _ hw) ((projection_mem_trace_iff Γ a w).mp hwT)
  have hzC := (clearWaistChord_iff_lift_component Γ a p.property.2.1 x (g • z)).mp hzS
  have hPre : IsPreconnected ((fun v : ℍ => g • v) '' N) :=
    isPreconnected_connectedComponentIn.image _ (isometry_smul ℍ g).continuous.continuousOn
  have hh := hPre.subset_connectedComponentIn (mem_image_of_mem (fun v : ℍ => g • v) hz) hGU
  rw [← connectedComponentIn_eq hzC] at hh
  apply hyS
  exact ⟨g, hg, (clearWaistChord_iff_lift_component Γ a p.property.2.1 x (g • y)).mpr
    (hh (mem_image_of_mem _ hyN))⟩

theorem measurableSet_waistSeparates : MeasurableSet {p : WaistSideRoot | waistSeparates p} := by
  obtain ⟨D, hD, hDense⟩ := TopologicalSpace.exists_countable_dense ℍ
  let O (y : ℍ) : Set WaistSideRoot :=
    {p | y ∉ translatedAxis p.val.1.1 p.val.1.2 ∧
      ¬sameWaistSide p.val.1.1 p.val.1.2 p.val.2 y}
  have hO (y : ℍ) : MeasurableSet (O y) := by
    have hRoot : Measurable (fun p : WaistSideRoot => p.val) := measurable_subtype_coe
    have h₁ : Measurable (fun p : WaistSideRoot => (p.val.1, y)) :=
      (measurable_fst.comp hRoot).prodMk measurable_const
    have h₂ : Measurable (fun p : WaistSideRoot => (p.val.1, (p.val.2, y))) :=
      (measurable_fst.comp hRoot).prodMk ((measurable_snd.comp hRoot).prodMk measurable_const)
    exact (measurableSet_translatedAxis.preimage h₁).compl.inter
      (measurableSet_sameWaistSide.preimage h₂).compl
  have he : {p : WaistSideRoot | waistSeparates p} = ⋃ y ∈ D, O y := by
    ext p
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨b, hb, hbD⟩ := hDense.inter_open_nonempty _ (isOpen_other_waist_lifts p) ⟨y, hy⟩
      exact mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨hbD, hb⟩⟩
    · intro h
      obtain ⟨b, hb⟩ := mem_iUnion.mp h
      obtain ⟨_, hb'⟩ := mem_iUnion.mp hb
      exact ⟨b, hb'⟩
  rw [he]
  exact MeasurableSet.biUnion hD fun y _ => hO y

/-- The test is exactly a different actual component downstairs. -/
theorem waistSeparates_iff_actual_other_component (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1)) :
    waistSeparates p ↔ ∃ v : OrbitSurface p.val.1.1,
      v ∉ projection p.val.1.1 '' axisSet p.val.1.2 ∧
        waistOpenSide p.val.1.1 p.val.1.2 p.val.2 ≠
          connectedComponentIn (projection p.val.1.1 '' axisSet p.val.1.2)ᶜ v := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let T := projection Γ '' axisSet a
  have hIff (y : ℍ) := sameWaistSide_iff_native_component Γ l a
    p.property.1 p.property.2.1 x y
  constructor
  · rintro ⟨y, hy, hyS⟩
    have hyT : projection Γ y ∉ T := (not_congr (projection_mem_trace_iff Γ a y)).mpr hy
    refine ⟨projection Γ y, hyT, fun he => hyS ((hIff y).mpr ?_)⟩
    rw [he]
    exact mem_connectedComponentIn hyT
  · rintro ⟨v, hv, hSep⟩
    obtain ⟨y, rfl⟩ := projection_surjective Γ v
    refine ⟨y, (not_congr (projection_mem_trace_iff Γ a y)).mp hv, ?_⟩
    intro hy
    exact hSep (connectedComponentIn_eq ((hIff y).mp hy))

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
