import Papers.WP.Proof.Topology.Clutching.MarkedLocalFrames

/-! Actual O(1) disk frames are transported through the existing analytic bundle
isomorphism. Their actual same-fiber transition, not just its winding number,
is identified with the marked cotangent transition. -/
set_option maxHeartbeats 800000
noncomputable section
namespace WP.Geometry.HyperplaneFrameInvariance
open ProjectiveNodal ProjectiveLineBundle MarkedFubiniStudy MarkedClutching FubiniStudy
open MarkedFrameInvariance WP.CircleLift Bundle Set Topology

/-- Pull back a genuine O(1) disk section into the original marked cotangent fibers. -/
def pullHyperplaneDiskFrame (a : Fin 4) (i : Bool)
    (τ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch i z))
    (z : ClosedDisk) : MarkedCotangent a (pointPatch i z) :=
  (markedCotangentHyperplaneFiberEquiv a (pointPatch i z)).symm (τ z)

lemma pullHyperplaneDiskFrame_image (a : Fin 4) (i : Bool)
    (τ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch i z)) (z : ClosedDisk) :
    markedCotangentHyperplaneFiberEquiv a (pointPatch i z) (pullHyperplaneDiskFrame a i τ z) =
      τ z := (markedCotangentHyperplaneFiberEquiv a (pointPatch i z)).apply_symm_apply _

lemma pullHyperplaneDiskFrame_continuous (a : Fin 4) (i : Bool)
    (τ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch i z))
    (hτ : Continuous (fun z : ClosedDisk => (⟨pointPatch i z, τ z⟩ : HyperplaneTotal))) :
    Continuous (fun z : ClosedDisk =>
      (⟨pointPatch i z, pullHyperplaneDiskFrame a i τ z⟩ : MarkedCotangentTotal a)) := by
  change Continuous (fun z : ClosedDisk =>
    (markedCotangentHyperplaneHomeomorph a).symm (⟨pointPatch i z, τ z⟩ : HyperplaneTotal))
  exact (markedCotangentHyperplaneHomeomorph a).symm.continuous.comp hτ

lemma pullHyperplaneDiskFrame_ne_zero (a : Fin 4) (i : Bool)
    (τ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch i z))
    (nτ : ∀ z, τ z ≠ 0) (z : ClosedDisk) : pullHyperplaneDiskFrame a i τ z ≠ 0 := by
  intro hz
  have h := pullHyperplaneDiskFrame_image a i τ z
  rw [hz, map_zero] at h
  exact nτ z h.symm

lemma pullHyperplaneDiskFrame_coordinate (a : Fin 4) (i : Bool)
    (τ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch i z)) (z : ClosedDisk) :
    diskCoefficient a i (extendDiskFrame a i (pullHyperplaneDiskFrame a i τ)) z =
      hyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z) (τ z) := by
  unfold diskCoefficient patchCoefficient
  rw [extendDiskFrame_apply, markedCotangentHyperplaneHomeomorph_fiber,
    pullHyperplaneDiskFrame_image]
  exact hyperplaneChartCoefficient_eq i _ (pointPatch_mem_lineChart i z)

/-- Ratio in one actual O(1) fiber: first transport the infinite-disk frame to
its identical finite-boundary base point, then evaluate both frames in the same chart. -/
def hyperplaneLocalFrameTransition
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z)) (z : Circle) : ℂ :=
  hyperplaneFiberEquiv false (pointPatch false (WP.CircleLift.boundaryPoint z))
      (pointPatch_mem_lineChart false (WP.CircleLift.boundaryPoint z))
      (inverse_boundary_base z ▸ τ₁ (WP.CircleLift.boundaryPoint z⁻¹)) /
    hyperplaneFiberEquiv false (pointPatch false (WP.CircleLift.boundaryPoint z))
      (pointPatch_mem_lineChart false (WP.CircleLift.boundaryPoint z))
      (τ₀ (WP.CircleLift.boundaryPoint z))

private lemma section_transport {B : Type*} {E : B → Type*} (s : ∀ b, E b)
    {b c : B} (h : b = c) : h ▸ s b = s c := by cases h; rfl

private lemma fiberMap_transport {B : Type*} {E F : B → Type*} (f : ∀ b, E b → F b)
    {b c : B} (h : b = c) (v : E b) : f c (h ▸ v) = h ▸ f b v := by cases h; rfl

lemma pullHyperplaneDiskFrame_extended_image (a : Fin 4)
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z)) (z : Circle) :
    markedCotangentHyperplaneFiberEquiv a (pointPatch false (WP.CircleLift.boundaryPoint z))
      (extendDiskFrame a true (pullHyperplaneDiskFrame a true τ₁)
        (pointPatch false (WP.CircleLift.boundaryPoint z))) =
      (inverse_boundary_base z ▸ τ₁ (WP.CircleLift.boundaryPoint z⁻¹)) := by
  have h := section_transport (extendDiskFrame a true (pullHyperplaneDiskFrame a true τ₁))
    (inverse_boundary_base z)
  rw [extendDiskFrame_apply] at h
  rw [← h, fiberMap_transport (fun b => markedCotangentHyperplaneFiberEquiv a b),
    pullHyperplaneDiskFrame_image]

lemma hyperplaneLocalFrameTransition_eq_marked (a : Fin 4)
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z)) (z : Circle) :
    hyperplaneLocalFrameTransition τ₀ τ₁ z =
      localFrameTransition a (pullHyperplaneDiskFrame a false τ₀)
        (pullHyperplaneDiskFrame a true τ₁) z := by
  unfold localFrameTransition actualFrameTransition patchCoefficient
  rw [markedCotangentHyperplaneHomeomorph_fiber, markedCotangentHyperplaneHomeomorph_fiber,
    hyperplaneChartCoefficient_eq false _ (finite_mem_chart z),
    hyperplaneChartCoefficient_eq false _ (finite_mem_chart z)]
  change hyperplaneLocalFrameTransition τ₀ τ₁ z =
    hyperplaneFiberEquiv false (pointPatch false (WP.CircleLift.boundaryPoint z))
      (pointPatch_mem_lineChart false (WP.CircleLift.boundaryPoint z))
      (markedCotangentHyperplaneFiberEquiv a _
        (extendDiskFrame a true (pullHyperplaneDiskFrame a true τ₁) _)) /
    hyperplaneFiberEquiv false (pointPatch false (WP.CircleLift.boundaryPoint z))
      (pointPatch_mem_lineChart false (WP.CircleLift.boundaryPoint z))
      (markedCotangentHyperplaneFiberEquiv a _
        (extendDiskFrame a false (pullHyperplaneDiskFrame a false τ₀) _))
  rw [pullHyperplaneDiskFrame_extended_image, extendDiskFrame_apply,
    pullHyperplaneDiskFrame_image]
  rfl

lemma hyperplaneLocalFrameTransition_smul
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z))
    (n₀ : ∀ z, τ₀ z ≠ 0) (z : Circle) :
    (inverse_boundary_base z ▸ τ₁ (WP.CircleLift.boundaryPoint z⁻¹)) =
      hyperplaneLocalFrameTransition τ₀ τ₁ z • τ₀ (WP.CircleLift.boundaryPoint z) := by
  have hm := localFrameTransition_smul 0 (pullHyperplaneDiskFrame 0 false τ₀)
    (pullHyperplaneDiskFrame 0 true τ₁) (pullHyperplaneDiskFrame_ne_zero 0 false τ₀ n₀) z
  have h := congrArg (markedCotangentHyperplaneFiberEquiv 0
    (pointPatch false (WP.CircleLift.boundaryPoint z))) hm
  rw [fiberMap_transport (fun b => markedCotangentHyperplaneFiberEquiv 0 b),
    pullHyperplaneDiskFrame_image,
    (markedCotangentHyperplaneFiberEquiv 0 (pointPatch false (WP.CircleLift.boundaryPoint z))).map_smul,
    pullHyperplaneDiskFrame_image] at h
  rwa [← hyperplaneLocalFrameTransition_eq_marked] at h

lemma hyperplaneLocalFrameTransition_continuous
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z, τ₀ z⟩ : HyperplaneTotal)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z, τ₁ z⟩ : HyperplaneTotal)))
    (n₀ : ∀ z, τ₀ z ≠ 0) : Continuous (hyperplaneLocalFrameTransition τ₀ τ₁) := by
  have he : hyperplaneLocalFrameTransition τ₀ τ₁ =
      localFrameTransition 0 (pullHyperplaneDiskFrame 0 false τ₀)
        (pullHyperplaneDiskFrame 0 true τ₁) :=
    funext (hyperplaneLocalFrameTransition_eq_marked 0 τ₀ τ₁)
  rw [he]
  exact actualFrameTransition_continuous 0 _ _
    (extendDiskFrame_continuous_on_disk 0 false _ (pullHyperplaneDiskFrame_continuous 0 false τ₀ h₀))
    (extendDiskFrame_continuous_on_disk 0 true _ (pullHyperplaneDiskFrame_continuous 0 true τ₁ h₁))
    (extendDiskFrame_ne_zero_on_disk 0 false _ (pullHyperplaneDiskFrame_ne_zero 0 false τ₀ n₀))

lemma hyperplaneLocalFrameTransition_ne_zero
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z))
    (n₀ : ∀ z, τ₀ z ≠ 0) (n₁ : ∀ z, τ₁ z ≠ 0) (z : Circle) :
    hyperplaneLocalFrameTransition τ₀ τ₁ z ≠ 0 := by
  rw [hyperplaneLocalFrameTransition_eq_marked 0 τ₀ τ₁]
  exact actualFrameTransition_ne_zero 0 _ _
    (extendDiskFrame_ne_zero_on_disk 0 false _ (pullHyperplaneDiskFrame_ne_zero 0 false τ₀ n₀))
    (extendDiskFrame_ne_zero_on_disk 0 true _ (pullHyperplaneDiskFrame_ne_zero 0 true τ₁ n₁)) z

/-- The phase of the actual O(1) transition between the given disk frames. -/
def hyperplaneLocalFrameBoundaryMap
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z, τ₀ z⟩ : HyperplaneTotal)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z, τ₁ z⟩ : HyperplaneTotal)))
    (n₀ : ∀ z, τ₀ z ≠ 0) (n₁ : ∀ z, τ₁ z ≠ 0) : C(Circle, Circle) :=
  phaseMap ⟨hyperplaneLocalFrameTransition τ₀ τ₁,
    hyperplaneLocalFrameTransition_continuous τ₀ τ₁ h₀ h₁ n₀⟩
    (hyperplaneLocalFrameTransition_ne_zero τ₀ τ₁ n₀ n₁)

lemma hyperplaneLocalFrameBoundaryMap_eq_marked (a : Fin 4)
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z, τ₀ z⟩ : HyperplaneTotal)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z, τ₁ z⟩ : HyperplaneTotal)))
    (n₀ : ∀ z, τ₀ z ≠ 0) (n₁ : ∀ z, τ₁ z ≠ 0) :
    hyperplaneLocalFrameBoundaryMap τ₀ τ₁ h₀ h₁ n₀ n₁ =
      localFrameBoundaryMap a (pullHyperplaneDiskFrame a false τ₀) (pullHyperplaneDiskFrame a true τ₁)
        (pullHyperplaneDiskFrame_continuous a false τ₀ h₀)
        (pullHyperplaneDiskFrame_continuous a true τ₁ h₁)
        (pullHyperplaneDiskFrame_ne_zero a false τ₀ n₀)
        (pullHyperplaneDiskFrame_ne_zero a true τ₁ n₁) := by
  apply DFunLike.ext
  intro z
  apply Circle.ext
  change hyperplaneLocalFrameTransition τ₀ τ₁ z / (‖hyperplaneLocalFrameTransition τ₀ τ₁ z‖ : ℂ) =
    localFrameTransition a (pullHyperplaneDiskFrame a false τ₀) (pullHyperplaneDiskFrame a true τ₁) z /
      (‖localFrameTransition a (pullHyperplaneDiskFrame a false τ₀) (pullHyperplaneDiskFrame a true τ₁) z‖ : ℂ)
  rw [hyperplaneLocalFrameTransition_eq_marked a τ₀ τ₁]

/-- Full arbitrary-frame conclusion on the same actual dual tautological bundle.
It follows from equality of the actual boundary maps through the analytic bundle isomorphism. -/
lemma winding_hyperplaneLocalFrameBoundaryMap (a : Fin 4)
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z))
    (h₀ : Continuous (fun z : ClosedDisk => (⟨pointPatch false z, τ₀ z⟩ : HyperplaneTotal)))
    (h₁ : Continuous (fun z : ClosedDisk => (⟨pointPatch true z, τ₁ z⟩ : HyperplaneTotal)))
    (n₀ : ∀ z, τ₀ z ≠ 0) (n₁ : ∀ z, τ₁ z ≠ 0) :
    winding (normalizedLoop (hyperplaneLocalFrameBoundaryMap τ₀ τ₁ h₀ h₁ n₀ n₁)) =
      winding (frameLoop a) := by
  rw [hyperplaneLocalFrameBoundaryMap_eq_marked a]
  exact winding_localFrameBoundaryMap a _ _ _ _ _ _

/-- The canonical O(1) disk frame is the inverse genuine fiber coordinate at one. -/
def canonicalHyperplaneDiskFrame (i : Bool) (z : ClosedDisk) : HyperplaneFiber (pointPatch i z) :=
  (hyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z)).symm 1

lemma canonicalHyperplaneDiskFrame_ne_zero (i : Bool) (z : ClosedDisk) :
    canonicalHyperplaneDiskFrame i z ≠ 0 := by
  intro h
  have he := (hyperplaneFiberEquiv i (pointPatch i z)
    (pointPatch_mem_lineChart i z)).apply_symm_apply (1 : ℂ)
  change hyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z)
    (canonicalHyperplaneDiskFrame i z) = 1 at he
  rw [h, map_zero] at he
  exact zero_ne_one he

lemma canonicalHyperplaneDiskFrame_eq_chart_inverse (i : Bool) (z : ClosedDisk) :
    canonicalHyperplaneDiskFrame i z = (hyperplaneTrivialization i).symm (pointPatch i z)
      (ContinuousLinearMap.id ℂ ℂ) := by
  apply (hyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z)).injective
  change hyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z)
    ((hyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z)).symm 1) = _
  rw [ContinuousLinearEquiv.apply_symm_apply,
    ← hyperplaneChartCoefficient_eq i
      (⟨pointPatch i z, (hyperplaneTrivialization i).symm (pointPatch i z)
        (ContinuousLinearMap.id ℂ ℂ)⟩ : HyperplaneTotal) (pointPatch_mem_lineChart i z)]
  unfold hyperplaneChartCoefficient
  rw [Trivialization.apply_mk_symm]
  · rfl
  · rw [hyperplaneTrivialization_baseSet]
    exact pointPatch_mem_lineChart i z

lemma canonicalHyperplaneDiskFrame_continuous (i : Bool) :
    Continuous (fun z : ClosedDisk =>
      (⟨pointPatch i z, canonicalHyperplaneDiskFrame i z⟩ : HyperplaneTotal)) := by
  have hc : Continuous (fun z : ClosedDisk =>
      (pointPatch i z, ContinuousLinearMap.id ℂ ℂ)) :=
    ((pointPatch_isOpenEmbedding i).continuous.comp continuous_subtype_val).prodMk continuous_const
  have hh := (hyperplaneTrivialization i).continuousOn_symm.comp_continuous hc (fun z =>
    ⟨by rw [hyperplaneTrivialization_baseSet]; exact pointPatch_mem_lineChart i z, mem_univ _⟩)
  apply hh.congr
  intro z
  change (⟨pointPatch i z, (hyperplaneTrivialization i).symm (pointPatch i z)
      (ContinuousLinearMap.id ℂ ℂ)⟩ : HyperplaneTotal) =
    ⟨pointPatch i z, canonicalHyperplaneDiskFrame i z⟩
  rw [canonicalHyperplaneDiskFrame_eq_chart_inverse]

lemma hyperplaneLocalFrameTransition_formula
    (τ₀ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch false z))
    (τ₁ : ∀ z : ClosedDisk, HyperplaneFiber (pointPatch true z)) (z : Circle) :
    hyperplaneLocalFrameTransition τ₀ τ₁ z =
      (z : ℂ) * hyperplaneFiberEquiv true (pointPatch true (WP.CircleLift.boundaryPoint z⁻¹))
        (pointPatch_mem_lineChart true (WP.CircleLift.boundaryPoint z⁻¹))
        (τ₁ (WP.CircleLift.boundaryPoint z⁻¹)) /
      hyperplaneFiberEquiv false (pointPatch false (WP.CircleLift.boundaryPoint z))
        (pointPatch_mem_lineChart false (WP.CircleLift.boundaryPoint z))
        (τ₀ (WP.CircleLift.boundaryPoint z)) := by
  rw [hyperplaneLocalFrameTransition_eq_marked 0 τ₀ τ₁]
  unfold localFrameTransition
  rw [actualFrameTransition_formula, pullHyperplaneDiskFrame_coordinate,
    pullHyperplaneDiskFrame_coordinate]

lemma canonicalHyperplaneDiskFrame_coordinate (i : Bool) (z : ClosedDisk) :
    hyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z)
      (canonicalHyperplaneDiskFrame i z) = 1 :=
  (hyperplaneFiberEquiv i (pointPatch i z) (pointPatch_mem_lineChart i z)).apply_symm_apply 1

lemma canonicalHyperplaneFrameTransition (z : Circle) :
    hyperplaneLocalFrameTransition (canonicalHyperplaneDiskFrame false)
      (canonicalHyperplaneDiskFrame true) z = (z : ℂ) := by
  rw [hyperplaneLocalFrameTransition_formula, canonicalHyperplaneDiskFrame_coordinate,
    canonicalHyperplaneDiskFrame_coordinate, mul_one, div_one]

lemma canonicalHyperplaneBoundaryMap_eq_id :
    hyperplaneLocalFrameBoundaryMap (canonicalHyperplaneDiskFrame false)
      (canonicalHyperplaneDiskFrame true) (canonicalHyperplaneDiskFrame_continuous false)
      (canonicalHyperplaneDiskFrame_continuous true) (canonicalHyperplaneDiskFrame_ne_zero false)
      (canonicalHyperplaneDiskFrame_ne_zero true) = ContinuousMap.id Circle := by
  apply DFunLike.ext
  intro z
  apply Circle.ext
  change hyperplaneLocalFrameTransition (canonicalHyperplaneDiskFrame false)
      (canonicalHyperplaneDiskFrame true) z /
    (‖hyperplaneLocalFrameTransition (canonicalHyperplaneDiskFrame false)
      (canonicalHyperplaneDiskFrame true) z‖ : ℂ) = (z : ℂ)
  rw [canonicalHyperplaneFrameTransition]
  simp only [Circle.norm_coe, Complex.ofReal_one, div_one]

end WP.Geometry.HyperplaneFrameInvariance
