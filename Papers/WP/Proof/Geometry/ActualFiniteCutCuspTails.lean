import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses
import Papers.WP.Proof.Geometry.CuspClassDeformations

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- The genuine closed deeper cusp lies wholly inside the same piece interior image. -/
theorem finiteCut_closed_cusp_inside (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    closure (cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCuspDepth Δ F z hz / 2) c) ⊆
      componentOrbitImage Δ F z := by
  let Γ := pieceGroup Δ F z
  let γ := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  have hd := finiteCutCuspDepth_pos Δ F z hz
  rw [cuspClassRegionAt_representative]
  change closure (OrbitSurface.projection Γ '' displacementRegion γ.val
    (finiteCutCuspDepth Δ F z hz / 2)) ⊆ _
  rw [closure_cuspRegion Γ γ.val P q (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) _ (by positivity)]
  rintro p ⟨x, hx, rfl⟩
  refine ⟨x, (finiteCutCuspRegion_inside Δ F z hz γ.val γ.property.1 γ.property.2.1).2 ?_, rfl⟩
  change dist x ((γ.val : SL(2, ℝ)) • x) < 2 * finiteCutCuspDepth Δ F z hz
  change dist x ((γ.val : SL(2, ℝ)) • x) ≤ 2 * (finiteCutCuspDepth Δ F z hz / 2) at hx
  linarith

/-- The source is the true full unbounded signed-period cylinder, with no finite
height cap or auxiliary end label substituted for the original cusp class. -/
abbrev finiteCutCuspTailSource (c : ParabolicCuspClass (pieceGroup Δ F z)) : Type :=
  AddCircle (cuspClassShift (pieceGroup Δ F z) c) ×
    Ici (cuspCutHeight (cuspClassShift (pieceGroup Δ F z) c) (finiteCutCuspDepth Δ F z hz / 2))

/-- The class map identifies the actual projected cusp regions at every real depth,
using the same original matrix before and after inclusion. -/
theorem finiteCutCuspRegion_ambient (e : ℝ) (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    ambientMap Δ F z '' cuspClassRegionAt (pieceGroup Δ F z) e c =
      cuspClassRegionAt Δ e (finiteCutCuspClassMap Δ F z hz c) := by
  refine Quotient.inductionOn c ?_
  intro γ
  change ambientMap Δ F z '' (OrbitSurface.projection (pieceGroup Δ F z) ''
    displacementRegion γ.val e) = OrbitSurface.projection Δ '' displacementRegion γ.val e
  rw [image_image]
  rfl

/-- The old entire closed tail really belongs to the piece interior image. -/
lemma finiteCut_closedTail_mem_component (c : ParabolicCuspClass (pieceGroup Δ F z))
    (p : finiteCutCuspTailSource Δ F z hz c) :
    actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
      (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
      (finiteCutCuspDepth Δ F z hz / 2) p ∈ componentOrbitImage Δ F z := by
  apply finiteCut_closed_cusp_inside Δ F z hz c
  rw [cuspClassRegionAt_representative]
  apply (range_actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
    (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
    (cuspClassShift_ne_zero _ c) (finiteCutCuspDepth Δ F z hz / 2)
    (div_pos (finiteCutCuspDepth_pos Δ F z hz) (by norm_num))).subset
  exact mem_range_self p

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- A closed cusp tail in the same intrinsic Q constructed by the area/geometry batches.
Its signed frame and period are derived internally from the same actual class. -/
def finiteCutCuspTail (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    C(finiteCutCuspTailSource Δ F z hz c,
      (finiteCutQuotientSurface Δ hf F hs hd z hz).Point) where
  toFun p := ⟨actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
      (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
      (finiteCutCuspDepth Δ F z hz / 2) p,
    Set.image_mono subset_closure (finiteCut_closedTail_mem_component Δ F z hz c p)⟩
  continuous_toFun := (actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
    (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
    (finiteCutCuspDepth Δ F z hz / 2)).continuous.subtype_mk _

lemma finiteCutCuspTail_coe (c : ParabolicCuspClass (pieceGroup Δ F z))
    (p : finiteCutCuspTailSource Δ F z hz c) :
    (finiteCutCuspTail Δ F z hz hf hs hd c p).val =
      actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
        (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
        (finiteCutCuspDepth Δ F z hz / 2) p := rfl

/-- Exact range in Q, retaining the original closed displacement tail. -/
theorem finiteCutCuspTail_range (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    range (finiteCutCuspTail Δ F z hz hf hs hd c) =
      Subtype.val ⁻¹' closure (cuspClassRegionAt (pieceGroup Δ F z)
        (finiteCutCuspDepth Δ F z hz / 2) c) := by
  have hr := range_actualClosedTail (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
    (cuspClassFrame _ c) (cuspClassShift _ c) (cuspClassFrame_form _ c)
    (cuspClassShift_ne_zero _ c) (finiteCutCuspDepth Δ F z hz / 2)
    (div_pos (finiteCutCuspDepth_pos Δ F z hz) (by norm_num))
  rw [cuspClassRegionAt_representative]
  ext p
  constructor
  · rintro ⟨a, rfl⟩
    apply hr.subset
    exact ⟨a, rfl⟩
  · intro hp
    obtain ⟨a, ha⟩ := hr.symm.subset hp
    exact ⟨a, Subtype.ext ha⟩

/-- The actual full tail is a closed embedding into this same Q; this is inherited
from the proved primitive cusp embedding, with membership in Q proved above. -/
theorem finiteCutCuspTail_isClosedEmbedding (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    IsClosedEmbedding (finiteCutCuspTail Δ F z hz hf hs hd c) := by
  have he := finiteCutCuspDepth_pos Δ F z hz
  have heq := finiteCutCuspDepth_lt_quarter Δ F z hz
  have hh := actualClosedTail_isClosedEmbedding (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
    (cuspClassPrimitive _ c).property (cuspClassFrame _ c) (cuspClassShift _ c)
    (cuspClassFrame_form _ c) (cuspClassShift_ne_zero _ c)
    (finiteCutCuspDepth Δ F z hz / 2) (by positivity) (by linarith)
  refine ⟨IsEmbedding.of_comp (finiteCutCuspTail Δ F z hz hf hs hd c).continuous
    continuous_subtype_val hh.isEmbedding, ?_⟩
  rw [finiteCutCuspTail_range]
  exact isClosed_closure.preimage continuous_subtype_val

/-- A genuine whole-cylinder homeomorphism onto the original closed cusp subset of Q. -/
def finiteCutCuspTailHomeomorph (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    finiteCutCuspTailSource Δ F z hz c ≃ₜ
      (Subtype.val ⁻¹' closure (cuspClassRegionAt (pieceGroup Δ F z)
        (finiteCutCuspDepth Δ F z hz / 2) c) :
          Set (finiteCutQuotientSurface Δ hf F hs hd z hz).Point) :=
  (finiteCutCuspTail_isClosedEmbedding Δ F z hz hf hs hd c).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (finiteCutCuspTail_range Δ F z hz hf hs hd c))

/-- Every tail point belongs to the actual interior; it does not land on a physical cut side. -/
theorem finiteCutCuspTail_inside (c : ParabolicCuspClass (pieceGroup Δ F z))
    (p : finiteCutCuspTailSource Δ F z hz c) :
    (finiteCutCuspTail Δ F z hz hf hs hd c p).val ∈ componentOrbitImage Δ F z := by
  apply finiteCut_closed_cusp_inside Δ F z hz c
  exact (finiteCutCuspTail_range Δ F z hz hf hs hd c).subset (mem_range_self p)

/-- The actual chosen signed-frame coordinate formula holds at every original lifted
point above the true cut height, including the closed horocycle endpoint. -/
theorem finiteCutCuspTail_project (c : ParabolicCuspClass (pieceGroup Δ F z)) (x : ℍ)
    (hx : cuspCutHeight (cuspClassShift (pieceGroup Δ F z) c)
        (finiteCutCuspDepth Δ F z hz / 2) ≤ (cuspCoordinates (cuspClassFrame _ c) x).2) :
    (finiteCutCuspTail Δ F z hz hf hs hd c
      (((cuspCoordinates (cuspClassFrame _ c) x).1 : AddCircle (cuspClassShift _ c)),
        ⟨(cuspCoordinates (cuspClassFrame _ c) x).2, hx⟩)).val =
      OrbitSurface.projection (pieceGroup Δ F z) x := by
  change cuspInclusion (pieceGroup Δ F z) (cuspClassPrimitive _ c).val
    ((parabolicQuotientHomeomorph (cuspClassFrame _ c) (cuspClassPrimitive _ c).val
      (cuspClassShift _ c) (cuspClassFrame_form _ c)).symm
        ((parabolicQuotientHomeomorph (cuspClassFrame _ c) (cuspClassPrimitive _ c).val
          (cuspClassShift _ c) (cuspClassFrame_form _ c)) (OrbitSurface.projection _ x))) = _
  rw [Homeomorph.symm_apply_apply, cuspInclusion_projection]

/-- The same pointwise parametrization commutes with the original ambient projection. -/
theorem finiteCutCuspTail_ambient_project (c : ParabolicCuspClass (pieceGroup Δ F z)) (x : ℍ)
    (hx : cuspCutHeight (cuspClassShift (pieceGroup Δ F z) c)
        (finiteCutCuspDepth Δ F z hz / 2) ≤ (cuspCoordinates (cuspClassFrame _ c) x).2) :
    closedPieceAmbientMap Δ F z (finiteCutCuspTail Δ F z hz hf hs hd c
      (((cuspCoordinates (cuspClassFrame _ c) x).1 : AddCircle (cuspClassShift _ c)),
        ⟨(cuspCoordinates (cuspClassFrame _ c) x).2, hx⟩)) = OrbitSurface.projection Δ x := by
  change ambientMap Δ F z _ = _
  rw [finiteCutCuspTail_project, ambientMap_project]

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- Empty F retains all actual ambient cusp classes, with no nonempty-cut exception. -/
theorem empty_cut_cusp_count (x : ℍ) :
    Nat.card (ParabolicCuspClass (pieceGroup Δ ∅ x)) = Nat.card (ParabolicCuspClass Δ) :=
  Nat.card_congr (Equiv.cast (congrArg ParabolicCuspClass (pieceGroup_empty Δ x)))

end WP.Geometry.HyperbolicModel.FiniteCut
