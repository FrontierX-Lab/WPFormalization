import Papers.WP.Proof.Geometry.ActualFiniteCutCanonicalArea
import Papers.WP.Proof.Geometry.ConvexDomainPrimitiveClasses

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.External.HyperbolicPacking

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- The original surface record on the actual intrinsic closed quotient; finite area,
convexity and full geodesic boundary are internally proved from the original finite cut. -/
def finiteCutQuotientSurface : QuotientSurface :=
  quotientSurface (pieceGroup Δ F z) (pieceDomain Δ F z) (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_geodesicallyConvex Δ F z)
    (pieceDomain_interior_nonempty Δ F z hz)
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    (pieceDomain_finite_area Δ hf F z hz)

lemma finiteCutQuotientSurface_point :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).Point =
      Space (pieceGroup Δ F z) (pieceDomain Δ F z) := rfl

lemma finiteCutQuotientSurface_domain :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).domain = pieceDomain Δ F z := rfl

lemma finiteCutQuotientSurface_area :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area =
      canonicalArea (pieceGroup Δ F z) (pieceDomain Δ F z) := rfl

lemma finiteCutQuotientSurface_project_value (x : ℍ) (hx : x ∈ pieceDomain Δ F z) :
    ((finiteCutQuotientSurface Δ hf F hs hd z hz).project x).val =
      OrbitSurface.projection (pieceGroup Δ F z) x :=
  projection_val_of_mem _ _ _ x hx

/-- The same actual quotient projection commutes pointwise with the original ambient quotient. -/
theorem finiteCutQuotientSurface_ambient_project (x : ℍ) (hx : x ∈ pieceDomain Δ F z) :
    closedPieceAmbientMap Δ F z ((finiteCutQuotientSurface Δ hf F hs hd z hz).project x) =
      OrbitSurface.projection Δ x := by
  change ambientMap Δ F z ((finiteCutQuotientSurface Δ hf F hs hd z hz).project x).val = _
  rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x hx, ambientMap_project]

theorem finiteCutQuotientSurface_area_bound :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area univ ≤ OrbitSurface.area Δ univ :=
  canonicalArea_le_ambient Δ F z hz

theorem finiteCutQuotientSurface_boundary_null :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area
      (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)) = 0 :=
  pieceDomain_boundary_area_zero Δ F z hz

/-- Every primitive class of the actual subgroup has a true axis in the same actual domain. -/
def finiteCutAxis (c : Classes.Primitive (pieceGroup Δ F z)) :
    PrimitiveAxis (finiteCutQuotientSurface Δ hf F hs hd z hz).Γ
      (finiteCutQuotientSurface Δ hf F hs hd z hz).domain :=
  representative (pieceGroup Δ F z) (pieceDomain Δ F z) (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_geodesicallyConvex Δ F z)
    ((pieceDomain_interior_nonempty Δ F z hz).mono interior_subset) c

/-- Actual unoriented primitive deck classes; no finite-list interface is assumed. -/
def finiteCutClassOf
    (u : PrimitiveAxis (finiteCutQuotientSurface Δ hf F hs hd z hz).Γ
      (finiteCutQuotientSurface Δ hf F hs hd z hz).domain) :
    Classes.Primitive (pieceGroup Δ F z) := classOf (pieceGroup Δ F z) (pieceDomain Δ F z) u

def finiteCutLength (c : Classes.Primitive (pieceGroup Δ F z)) : ℝ :=
  (finiteCutAxis Δ hf F hs hd z hz c).period

def finiteCutTrace (c : Classes.Primitive (pieceGroup Δ F z)) :
    Set (finiteCutQuotientSurface Δ hf F hs hd z hz).Point :=
  (finiteCutQuotientSurface Δ hf F hs hd z hz).project ''
    range (finiteCutAxis Δ hf F hs hd z hz c).axis

lemma finiteCutAxis_axis (c : Classes.Primitive (pieceGroup Δ F z)) :
    (finiteCutAxis Δ hf F hs hd z hz c).axis =
      (Classes.representative (pieceGroup Δ F z) c).axis := rfl

lemma finiteCutClassOf_representative (c : Classes.Primitive (pieceGroup Δ F z)) :
    finiteCutClassOf Δ hf F hs hd z hz (finiteCutAxis Δ hf F hs hd z hz c) = c :=
  class_representative _ _ _ _ _ _ c

lemma finiteCutClassOf_eq_iff
    (u v : PrimitiveAxis (finiteCutQuotientSurface Δ hf F hs hd z hz).Γ
      (finiteCutQuotientSurface Δ hf F hs hd z hz).domain) :
    finiteCutClassOf Δ hf F hs hd z hz u = finiteCutClassOf Δ hf F hs hd z hz v ↔
      conjugateOrInverse u.deck v.deck := class_eq_iff _ _ u v

lemma finiteCutLength_eq (c : Classes.Primitive (pieceGroup Δ F z)) :
    finiteCutLength Δ hf F hs hd z hz c = Classes.length (pieceGroup Δ F z) c := rfl

lemma finiteCut_period_class
    (u : PrimitiveAxis (finiteCutQuotientSurface Δ hf F hs hd z hz).Γ
      (finiteCutQuotientSurface Δ hf F hs hd z hz).domain) :
    finiteCutLength Δ hf F hs hd z hz (finiteCutClassOf Δ hf F hs hd z hz u) = u.period :=
  period_class _ _ _ _ _ _ u

lemma finiteCut_trace_class
    (u : PrimitiveAxis (finiteCutQuotientSurface Δ hf F hs hd z hz).Γ
      (finiteCutQuotientSurface Δ hf F hs hd z hz).domain) :
    finiteCutTrace Δ hf F hs hd z hz (finiteCutClassOf Δ hf F hs hd z hz u) =
      (finiteCutQuotientSurface Δ hf F hs hd z hz).project '' range u.axis :=
  trace_class _ _ _ _ _ _ _ u

lemma finiteCutTrace_values (c : Classes.Primitive (pieceGroup Δ F z)) :
    Subtype.val '' finiteCutTrace Δ hf F hs hd z hz c = Classes.trace (pieceGroup Δ F z) c :=
  representative_trace _ _ _ _ _ _ _ c

/-- The actual intrinsic primitive trace has its true image in the original ambient surface.
No assertion that its ambient primitive class is distinct or even primitive is inserted. -/
theorem finiteCutTrace_ambient (c : Classes.Primitive (pieceGroup Δ F z)) :
    closedPieceAmbientMap Δ F z '' finiteCutTrace Δ hf F hs hd z hz c =
      OrbitSurface.projection Δ '' range (Classes.representative (pieceGroup Δ F z) c).axis := by
  ext p
  constructor
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨x, hx, hxq⟩ := hq
    have hxC : x ∈ pieceDomain Δ F z := by
      obtain ⟨t, rfl⟩ := hx
      exact (finiteCutAxis Δ hf F hs hd z hz c).in_domain t
    refine ⟨x, hx, ?_⟩
    exact (finiteCutQuotientSurface_ambient_project Δ hf F hs hd z hz x hxC).symm.trans
      ((congrArg (closedPieceAmbientMap Δ F z) hxq).trans hqp)
  · rintro ⟨x, hx, rfl⟩
    have hxC : x ∈ pieceDomain Δ F z := by
      obtain ⟨t, rfl⟩ := hx
      exact (finiteCutAxis Δ hf F hs hd z hz c).in_domain t
    exact ⟨(finiteCutQuotientSurface Δ hf F hs hd z hz).project x, ⟨x, hx, rfl⟩,
      finiteCutQuotientSurface_ambient_project Δ hf F hs hd z hz x hxC⟩

/-- The previously constructed original boundary generator defines its actual intrinsic class. -/
def originalBoundaryPrimitive (c : Classes.Primitive Δ) (hcF : c ∈ F) (γ : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z)) :
    Classes.Primitive (pieceGroup Δ F z) :=
  Classes.classOf (pieceGroup Δ F z) (cutLiftPrimitiveAxis Δ F hs hd z hz c hcF γ hL)

lemma originalBoundaryPrimitive_length (c : Classes.Primitive Δ) (hcF : c ∈ F) (γ : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z)) :
    finiteCutLength Δ hf F hs hd z hz (originalBoundaryPrimitive Δ F hs hd z hz c hcF γ hL) =
      Classes.length Δ c :=
  Classes.length_classOf _ (cutLiftPrimitiveAxis Δ F hs hd z hz c hcF γ hL)

lemma originalBoundaryPrimitive_trace (c : Classes.Primitive Δ) (hcF : c ∈ F) (γ : Δ)
    (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z)) :
    finiteCutTrace Δ hf F hs hd z hz (originalBoundaryPrimitive Δ F hs hd z hz c hcF γ hL) =
      (finiteCutQuotientSurface Δ hf F hs hd z hz).project '' range (cutLiftAxis Δ c γ) := by
  let u := restrictAxis (pieceGroup Δ F z) (pieceDomain Δ F z) (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_geodesicallyConvex Δ F z)
    ((pieceDomain_interior_nonempty Δ F z hz).mono interior_subset)
    (cutLiftPrimitiveAxis Δ F hs hd z hz c hcF γ hL)
  exact finiteCut_trace_class Δ hf F hs hd z hz u

/-- The original empty-cut branch recovers the entire ambient area exactly. -/
theorem empty_cut_canonical_area (x : ℍ) :
    canonicalArea (pieceGroup Δ ∅ x) (pieceDomain Δ ∅ x) univ = OrbitSurface.area Δ univ := by
  have hx : x ∈ cutOpen Δ ∅ := by simp [cutOpen, upstairsCut, cutTrace]
  rw [canonicalArea_univ _ _ (pieceDomain_invariant Δ ∅ x) (pieceDomain_closed Δ ∅ x),
    pieceDomain_area_eq_interior Δ ∅ x hx,
    ← ambientMap_area_image Δ ∅ x _ (componentOrbitImage_open Δ ∅ x).measurableSet subset_rfl,
    ambientMap_image_component]
  change OrbitSurface.area Δ (OrbitSurface.projection Δ '' cutComponent Δ ∅ x) = _
  rw [cutComponent_empty, image_univ_of_surjective (OrbitSurface.projection_surjective Δ)]

end WP.Geometry.HyperbolicModel.FiniteCut
