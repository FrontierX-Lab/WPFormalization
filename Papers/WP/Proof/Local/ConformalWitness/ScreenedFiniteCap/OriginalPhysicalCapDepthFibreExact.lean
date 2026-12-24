import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPhysicalCapDepthFibre
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RetainedWaistLift
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalExactCapDepthArea

/-! The omission fibre on the original closed source is exactly the
intrinsic geometric tail of the same cap. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WordGraphBorel WP.V5.Local.WindowGroup
open WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "capArea" j => ENNReal.ofReal (2*Real.pi*((j : ℝ) + 1))

set_option maxHeartbeats 500000 in
-- The source and lifted tails are compared in the same physical covering.
open scoped Classical in
/-- The full original depth-omitted fibre is the projected tail of its
unique physical cap of the fixed planar area. -/
theorem original_planar_cap_depth_fibre_eq_lifted_tail
    (a : NativeAxialPrimitive Γ) (z : ℍ) (hz : z ∉ translatedAxis Γ a.val)
    (hs : hasSimpleWaistTrace Γ a.val) (j : ℕ) (hA : (capArea j) + (capArea j) < area Γ univ)
    (hArea : waistOpenSideArea Γ a.val z = capArea j)
    (hC : let p : WaistSideRoot := ⟨((Γ, a.val), z), a.property.1.1, a.property.2, hz⟩
      hasAtLeastCuspClasses (waistSideGroup p) (j + 2) ∧
        ¬hasAtLeastCuspClasses (waistSideGroup p) (j + 3))
    (t : ℝ) :
    let p : WaistSideRoot := ⟨((Γ, a.val), z), a.property.1.1, a.property.2, hz⟩
    originalPlanarCapDepthFibre Γ l (nativeAxialClass Γ l a) j t =
      projection Γ '' {x ∈ waistLiftSide p | groupDeepCusp (waistSideGroup p) x t} := by
  let p : WaistSideRoot := ⟨((Γ, a.val), z), a.property.1.1, a.property.2, hz⟩
  apply Subset.antisymm
  · rintro q ⟨b, w, hw, hClass, hSimple, hAreaW, _, hDeep, hq⟩
    rw [← hq]
    exact original_small_cap_deep_root_in_same_fibre Γ l b a w z hw hz hClass
      hSimple (capArea j) hAreaW hArea hA t hDeep
  · rintro q ⟨x,⟨hx, hDepth⟩, rfl⟩
    have hxOff : x ∉ translatedAxis Γ a.val := connectedComponentIn_subset _ _ hx
    let r : WaistSideRoot := ⟨((Γ, a.val), x), a.property.1.1, a.property.2, hxOff⟩
    have hSide : waistLiftSide r = waistLiftSide p := (connectedComponentIn_eq hx).symm
    have hGroup : waistSideGroup r = waistSideGroup p := by
      apply Subtype.ext
      apply states_eq_of_groups_eq
      change (MulAction.stabilizer (Deck Γ) (waistLiftSide r)).map Γ.val.group.subtype =
        (MulAction.stabilizer (Deck Γ) (waistLiftSide p)).map Γ.val.group.subtype
      rw [hSide]
    have hxArea : waistOpenSideArea Γ a.val x = capArea j :=
      (waistOpenSideArea_eq_of_shared_side r p l l hSide hGroup).trans hArea
    refine ⟨a, x, hxOff, rfl, hs, hxArea,?_,?_, rfl⟩
    · exact hGroup.symm ▸ hC
    · change groupDeepCusp (waistSideGroup r) x t
      exact hGroup.symm ▸ hDepth

set_option maxHeartbeats 500000 in
-- The rooted membership equivalence unfolds the original quotient projection.
open scoped Classical in
/-- Changing the lift of the physical root cannot change the depth
decision for this actual waist's unique small cap. -/
theorem original_cap_root_depth_iff_projected_omission
    (a : NativeAxialPrimitive Γ) (z : ℍ) (hz : z ∉ translatedAxis Γ a.val)
    (hs : hasSimpleWaistTrace Γ a.val) (j : ℕ) (hA : (capArea j) + (capArea j) < area Γ univ)
    (hArea : waistOpenSideArea Γ a.val z = capArea j)
    (hC : let p : WaistSideRoot := ⟨((Γ, a.val), z), a.property.1.1, a.property.2, hz⟩
      hasAtLeastCuspClasses (waistSideGroup p) (j + 2) ∧
        ¬hasAtLeastCuspClasses (waistSideGroup p) (j + 3))
    (t : ℝ) :
    let p : WaistSideRoot := ⟨((Γ, a.val), z), a.property.1.1, a.property.2, hz⟩
    waistSideDeepCusp p t ↔
      projection Γ z ∈ originalPlanarCapDepthFibre Γ l (nativeAxialClass Γ l a) j t := by
  let p : WaistSideRoot := ⟨((Γ, a.val), z), a.property.1.1, a.property.2, hz⟩
  rw [original_planar_cap_depth_fibre_eq_lifted_tail Γ l a z hz hs j hA hArea hC t]
  constructor
  · intro h
    exact ⟨z,⟨mem_connectedComponentIn hz, h⟩, rfl⟩
  · rintro ⟨x,⟨hx, hDeep⟩, hProj⟩
    by_contra h
    obtain ⟨d, hd⟩ := (projection_eq_iff Γ z x).mp hProj.symm
    have hdAct : (d : PSL2) • z = x := hd
    have hStab : (d : PSL2) ∈ waistSideStabilizer p := by
      apply (mem_waistSideStabilizer_iff p _).mpr
      refine ⟨d.property,?_⟩
      apply (clearWaistChord_iff_lift_component Γ a.val a.property.2 z _).mpr
      change (d : PSL2) • z ∈ waistLiftSide p
      rwa [hdAct]
    let e : Deck (waistSideGroup p) := ⟨d.val, hStab⟩
    have hKept := ((waistRetainedLift_root_orbit p l t h).2 e).2
    change ¬groupDeepCusp (waistSideGroup p) ((d : PSL2) • z) t at hKept
    rw [hdAct] at hKept
    exact hKept hDeep

set_option maxHeartbeats 500000 in
-- The projected tail equality uses the same actual labels and geometric area.
open scoped Classical in
/-- The projected omission fibre loses exactly one unit-cusp tail
per actual inherited cusp. -/
theorem original_planar_cap_depth_fibre_area_eq
    (a : NativeAxialPrimitive Γ) (z : ℍ) (hz : z ∉ translatedAxis Γ a.val)
    (hs : hasSimpleWaistTrace Γ a.val) (j : ℕ) (hA : (capArea j) + (capArea j) < area Γ univ)
    (hFinite : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hArea : waistOpenSideArea Γ a.val z = capArea j)
    (hC : let p : WaistSideRoot := ⟨((Γ, a.val), z), a.property.1.1, a.property.2, hz⟩
      hasAtLeastCuspClasses (waistSideGroup p) (j + 2) ∧
        ¬hasAtLeastCuspClasses (waistSideGroup p) (j + 3))
    (t : ℝ) (ht : 0 ≤ t) :
    area Γ (originalPlanarCapDepthFibre Γ l (nativeAxialClass Γ l a) j t) =
      ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t)) := by
  let p : WaistSideRoot := ⟨((Γ, a.val), z), a.property.1.1, a.property.2, hz⟩
  obtain ⟨lK,⟨β⟩⟩ := actual_original_planar_cap_cusp_labels p l a.property.1 hs hFinite j hArea hC
  rw [original_planar_cap_depth_fibre_eq_lifted_tail Γ l a z hz hs j hA hArea hC t]
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    actual_original_waist_depth_area_eq p l lK hs β t ht

open scoped Classical in
private theorem isOpen_fixed_groupDeepCusp (H : SurfaceGroup) (t : ℝ) :
    IsOpen {z | groupDeepCusp H z t} := by
  let P := {a : PSL2 // a ∈ H.val.group ∧ a ≠ 1 ∧ ¬IsAxial a}
  let U (a : P) := {z : ℍ | dist z (a.val • z) < 2 * Real.arsinh (Real.exp (-t) / 2)}
  have hEq : {z | groupDeepCusp H z t} = ⋃ a : P, U a := by
    ext z
    constructor
    · rintro ⟨a, hDeck, hOne, hPar, hNear⟩
      exact mem_iUnion.mpr ⟨⟨a, hDeck, hOne, hPar⟩, hNear⟩
    · intro hz
      obtain ⟨a, ha⟩ := mem_iUnion.mp hz
      exact ⟨a.val, a.property.1, a.property.2.1, a.property.2.2, ha⟩
  rw [hEq]
  exact isOpen_iUnion (fun a => isOpen_lt (continuous_id.dist (pslToIsometryHom a.val).continuous)
    continuous_const)

set_option maxHeartbeats 500000 in
-- The open quotient map transports the intrinsic cusp depth set.
open scoped Classical in
/-- The genuine projected omission fibre is open on the actual surface.
The exact screened count may use this fibre directly for area rooting. -/
theorem isOpen_original_planar_cap_depth_fibre
    (c : Classes.Primitive l.group) (j : ℕ)
    (hA : (capArea j) + (capArea j) < area Γ univ) (t : ℝ) :
    IsOpen (originalPlanarCapDepthFibre Γ l c j t) := by
  by_cases h : (originalPlanarCapDepthFibre Γ l c j t).Nonempty
  · obtain ⟨q, a, z, hz, hClass, hs, hArea, hC, _, _⟩ := h
    let p : WaistSideRoot := ⟨((Γ, a.val), z), a.property.1.1, a.property.2, hz⟩
    rw [← hClass, original_planar_cap_depth_fibre_eq_lifted_tail Γ l a z hz hs j hA hArea hC t]
    exact (isOpenQuotientMap_projection Γ).isOpenMap _
      ((isOpen_waistLiftSide p).inter (isOpen_fixed_groupDeepCusp (waistSideGroup p) t))
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isOpen_empty

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
