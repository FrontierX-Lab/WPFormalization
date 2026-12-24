import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SmallCapSide
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CrossingOppositeSides

/-! The physical components and areas used by the PSL window agree with
those of the same original SL cut catalogue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordGraphBorel WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "A" => WP.Geometry.HyperbolicModel.OrbitSurface.area l.group

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
/-- Avoiding the lifted PSL waist is exactly avoiding its original
closed SL trace on the same covering plane. -/
theorem projection_avoids_original_trace_iff (a : PSL2) (c : Classes.Primitive l.group)
    (hTrace : Classes.trace l.group c = π '' axisSet a) (z : ℍ) :
    π z ∉ Classes.trace l.group c ↔ z ∉ translatedAxis Γ a := by
  have hT : (liftHomeomorph Γ l) '' Classes.trace l.group c = projection Γ '' axisSet a := by
    rw [hTrace,image_image]
    rfl
  rw [← projection_mem_trace_iff Γ a, ← hT]
  exact not_congr ((liftHomeomorph Γ l).injective.mem_set_image.symm)

/-- The area of the component read by the PSL window is the area of that
very component in the original full SL quotient. -/
theorem original_waist_open_side_area (a : PSL2) (c : Classes.Primitive l.group)
    (hTrace : Classes.trace l.group c = π '' axisSet a) (z : ℍ)
    (hz : π z ∉ Classes.trace l.group c) :
    area Γ (waistOpenSide Γ a z) =
      A (connectedComponentIn (Classes.trace l.group c)ᶜ (π z)) := by
  let e := liftHomeomorph Γ l
  have hT : e '' Classes.trace l.group c = projection Γ '' axisSet a := by
    rw [hTrace,image_image]
    rfl
  have hI := e.image_connectedComponentIn (show π z ∈ (Classes.trace l.group c)ᶜ from hz)
  rw [e.image_compl,hT] at hI
  change e '' connectedComponentIn (Classes.trace l.group c)ᶜ (π z) = waistOpenSide Γ a z at hI
  have hMP : MeasurePreserving e A (area Γ) := NativeQuotient.liftForward_measurePreserving Γ l
  have hEmb : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
  rw [← hI, ← hMP.map_eq, hEmb.map_apply, e.injective.preimage_image]

/-- Separation of the actual printed cut implies separation of the
window waist, with a genuine pair of downstairs complement components. -/
theorem native_waist_separates_of_cut_components_two
    (a : PSL2) (hp : IsPrimitiveIn Γ.val.group a) (ha : IsAxial a)
    (c : Classes.Primitive l.group) (hTrace : Classes.trace l.group c = π '' axisSet a)
    (hs : InjOn (π ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hf : A univ ≠ ⊤) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass l.group)
    (hTwo : (singletonWaistCutData l.group c hs hf β).components = 2)
    (x : ℍ) (hx : x ∉ translatedAxis Γ a) :
    waistSeparates ⟨((Γ,a),x),hp.1,ha,hx⟩ := by
  obtain ⟨u,hu,v,hv,huv⟩ := singletonWaistCutData_two_has_distinct_sides l.group c hs hf β hTwo
  obtain ⟨y,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group u
  obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group v
  have hy := (projection_avoids_original_trace_iff Γ l a c hTrace y).mp hu
  have hz := (projection_avoids_original_trace_iff Γ l a c hTrace z).mp hv
  by_cases hxy : sameWaistSide Γ a x y
  · refine ⟨z,hz,?_⟩
    intro h
    apply huv
    have hy' := (sameWaistSide_iff_original_component Γ l a hp.1 ha x y).mp hxy
    have hz' := (sameWaistSide_iff_original_component Γ l a hp.1 ha x z).mp h
    rw [hTrace, ← connectedComponentIn_eq hy']
    exact hz'
  · exact ⟨y,hy,hxy⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
