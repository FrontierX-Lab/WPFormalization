import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge
variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (C : Set ℍ)

/-- Forget only the true domain-containment proof, keeping every actual geometric datum. -/
def forgetAxis (u : PrimitiveAxis (DeckGroup Γ) C) : PrimitiveAxis (DeckGroup Γ) univ where
  deck := u.deck
  axis := u.axis
  isometry := u.isometry
  period := u.period
  period_pos := u.period_pos
  translates := u.translates
  in_domain _ := mem_univ _
  primitive := u.primitive

variable (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hne : C.Nonempty)

/-- The new containment field is supplied by the proved actual axis theorem. -/
def restrictAxis (u : PrimitiveAxis (DeckGroup Γ) univ) : PrimitiveAxis (DeckGroup Γ) C where
  deck := u.deck
  axis := u.axis
  isometry := u.isometry
  period := u.period
  period_pos := u.period_pos
  translates := u.translates
  in_domain t := primitiveAxis_range_subset Γ C hInv hc hconv hne u (mem_range_self t)
  primitive := u.primitive

@[simp] lemma forget_restrictAxis (u : PrimitiveAxis (DeckGroup Γ) univ) :
    forgetAxis Γ C (restrictAxis Γ C hInv hc hconv hne u) = u := rfl

@[simp] lemma restrict_forgetAxis (u : PrimitiveAxis (DeckGroup Γ) C) :
    restrictAxis Γ C hInv hc hconv hne (forgetAxis Γ C u) = u := rfl

/-- Exactly the original ambient class set, not a chosen catalog or a boundary-only quotient. -/
def representative (c : Classes.Primitive Γ) : PrimitiveAxis (DeckGroup Γ) C :=
  restrictAxis Γ C hInv hc hconv hne (Classes.representative Γ c)

def classOf (u : PrimitiveAxis (DeckGroup Γ) C) : Classes.Primitive Γ :=
  Classes.classOf Γ (forgetAxis Γ C u)

lemma class_representative (c : Classes.Primitive Γ) :
    classOf Γ C (representative Γ C hInv hc hconv hne c) = c := by
  simpa only [classOf, representative, forget_restrictAxis] using Classes.class_representative Γ c

omit [IsCancelSMul Γ ℍ] in
lemma class_eq_iff (u v : PrimitiveAxis (DeckGroup Γ) C) :
    classOf Γ C u = classOf Γ C v ↔ conjugateOrInverse u.deck v.deck :=
  Classes.class_eq_iff Γ (forgetAxis Γ C u) (forgetAxis Γ C v)

lemma period_class (u : PrimitiveAxis (DeckGroup Γ) C) :
    (representative Γ C hInv hc hconv hne (classOf Γ C u)).period = u.period :=
  Classes.period_class Γ (forgetAxis Γ C u)

omit [IsCancelSMul Γ ℍ] in
lemma subtype_image_axis (base : C) (u : PrimitiveAxis (DeckGroup Γ) C) :
    Subtype.val '' (projection Γ C base '' range u.axis) =
      OrbitSurface.projection Γ '' range u.axis := by
  rw [image_image]
  apply Set.EqOn.image_eq
  rintro z ⟨t, rfl⟩
  exact projection_val_of_mem Γ C base (u.axis t) (u.in_domain t)

lemma trace_class (base : C) (u : PrimitiveAxis (DeckGroup Γ) C) :
    projection Γ C base '' range (representative Γ C hInv hc hconv hne (classOf Γ C u)).axis =
      projection Γ C base '' range u.axis := by
  apply (Set.image_injective.mpr (Subtype.val_injective :
    Function.Injective (Subtype.val : Space Γ C → OrbitSurface Γ)))
  rw [subtype_image_axis, subtype_image_axis]
  exact Classes.trace_class Γ (forgetAxis Γ C u)

lemma representative_trace (base : C) (c : Classes.Primitive Γ) :
    Subtype.val '' (projection Γ C base '' range (representative Γ C hInv hc hconv hne c).axis) =
      Classes.trace Γ c := by
  rw [subtype_image_axis]
  rfl

include hInv hc hconv hne in
lemma ambient_trace_subset (c : Classes.Primitive Γ) : Classes.trace Γ c ⊆ imageDomain Γ C := by
  rintro _ ⟨z, ⟨t, rfl⟩, rfl⟩
  exact ⟨(Classes.representative Γ c).axis t,
    primitiveAxis_range_subset Γ C hInv hc hconv hne _ (mem_range_self t), rfl⟩

/-- The ordinary trivial-group case has no primitive axes; no witness is selected in it. -/
lemma no_primitiveAxis_of_subsingleton [Subsingleton Γ]
    (u : PrimitiveAxis (DeckGroup Γ) C) : False := by
  have hγ : (deckEquiv Γ).symm u.deck = 1 := Subsingleton.elim _ _
  have hd : u.deck = 1 := by
    apply (deckEquiv Γ).symm.injective
    simpa only [map_one] using hγ
  exact u.primitive 1 2 (by norm_num) (by simp [hd])

lemma classes_isEmpty_of_subsingleton [Subsingleton Γ] : IsEmpty (Classes.Primitive Γ) := by
  refine ⟨fun c => ?_⟩
  induction c using Quotient.inductionOn with
  | h u => exact no_primitiveAxis_of_subsingleton Γ univ u

end WP.Geometry.HyperbolicModel.ConvexDomain
