import Papers.WP.Proof.Geometry.ProjectiveNodalFamily

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open OnePoint Set Topology

def leftComponent (x : PLine) : Fiber 0 :=
  ⟨(x, ((0 : ℂ) : PLine)), (equation_zero _ _).mpr (Or.inr rfl)⟩

def rightComponent (y : PLine) : Fiber 0 :=
  ⟨(((0 : ℂ) : PLine), y), (equation_zero _ _).mpr (Or.inl rfl)⟩

def node : Fiber 0 := leftComponent ((0 : ℂ) : PLine)

theorem continuous_leftComponent : Continuous leftComponent :=
  (continuous_id.prodMk continuous_const).subtype_mk _

theorem continuous_rightComponent : Continuous rightComponent :=
  (continuous_const.prodMk continuous_id).subtype_mk _

theorem leftComponent_injective : Function.Injective leftComponent :=
  fun _ _ h => congrArg (fun p : Fiber 0 => p.val.1) h

theorem rightComponent_injective : Function.Injective rightComponent :=
  fun _ _ h => congrArg (fun p : Fiber 0 => p.val.2) h

theorem leftComponent_isClosedEmbedding : IsClosedEmbedding leftComponent :=
  continuous_leftComponent.isClosedEmbedding leftComponent_injective

theorem rightComponent_isClosedEmbedding : IsClosedEmbedding rightComponent :=
  continuous_rightComponent.isClosedEmbedding rightComponent_injective

theorem left_eq_right_iff (x y : PLine) :
    leftComponent x = rightComponent y ↔ x = ((0 : ℂ) : PLine) ∧ y = ((0 : ℂ) : PLine) := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : Fiber 0 => p.val.1) h,
      (congrArg (fun p : Fiber 0 => p.val.2) h).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem components_cover (p : Fiber 0) :
    p ∈ range leftComponent ∪ range rightComponent := by
  rcases (equation_zero _ _).mp p.property with h | h
  · right
    exact ⟨p.val.2, Subtype.ext (Prod.ext h.symm rfl)⟩
  · left
    exact ⟨p.val.1, Subtype.ext (Prod.ext rfl h.symm)⟩

theorem components_intersection : range leftComponent ∩ range rightComponent = {node} := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    have hx := ((left_eq_right_iff x y).mp hy.symm).1
    subst x
    rfl
  · rintro rfl
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- The disjoint union of two actual projective lines, before identifying the node. -/
abbrev Normalization := PLine ⊕ PLine

def normalizationMap : Normalization → Fiber 0 := Sum.elim leftComponent rightComponent

theorem continuous_normalizationMap : Continuous normalizationMap :=
  continuous_leftComponent.sumElim continuous_rightComponent

theorem normalizationMap_surjective : Function.Surjective normalizationMap := by
  intro p
  rcases components_cover p with ⟨x, hx⟩ | ⟨y, hy⟩
  · exact ⟨Sum.inl x, hx⟩
  · exact ⟨Sum.inr y, hy⟩

/-- This kernel identifies exactly the two node preimages, as the next lemmas show. -/
def nodeSetoid : Setoid Normalization := Setoid.ker normalizationMap

@[simp] theorem nodeSetoid_left_left (x y : PLine) :
    nodeSetoid.r (Sum.inl x) (Sum.inl y) ↔ x = y := leftComponent_injective.eq_iff

@[simp] theorem nodeSetoid_right_right (x y : PLine) :
    nodeSetoid.r (Sum.inr x) (Sum.inr y) ↔ x = y := rightComponent_injective.eq_iff

@[simp] theorem nodeSetoid_left_right (x y : PLine) :
    nodeSetoid.r (Sum.inl x) (Sum.inr y) ↔ x = ((0 : ℂ) : PLine) ∧ y = ((0 : ℂ) : PLine) :=
  left_eq_right_iff x y

/-- The genuine quotient topology on the two projective components glued at their origins. -/
abbrev NodeGluing := Quotient nodeSetoid

def gluingMap : NodeGluing → Fiber 0 := Quotient.lift normalizationMap (fun _ _ h => h)

theorem continuous_gluingMap : Continuous gluingMap :=
  continuous_normalizationMap.quotient_lift _

theorem gluingMap_bijective : Function.Bijective gluingMap := by
  constructor
  · intro p q
    induction p using Quotient.inductionOn with | h p =>
      induction q using Quotient.inductionOn with | h q =>
        exact fun h => Quotient.sound h
  · intro p
    obtain ⟨x, hx⟩ := normalizationMap_surjective p
    exact ⟨Quotient.mk nodeSetoid x, hx⟩

/-- The actual zero fiber, with its original subspace topology, is the node gluing. -/
def nodeGluingHomeomorph : NodeGluing ≃ₜ Fiber 0 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective gluingMap gluingMap_bijective) continuous_gluingMap

@[simp] theorem nodeGluingHomeomorph_left (x : PLine) :
    nodeGluingHomeomorph (Quotient.mk nodeSetoid (Sum.inl x)) = leftComponent x := rfl

@[simp] theorem nodeGluingHomeomorph_right (y : PLine) :
    nodeGluingHomeomorph (Quotient.mk nodeSetoid (Sum.inr y)) = rightComponent y := rfl

instance zeroFiberCompact : CompactSpace (Fiber 0) := nodeGluingHomeomorph.compactSpace

theorem fiber_compact (t : ℂ) : CompactSpace (Fiber t) := by
  by_cases ht : t = 0
  · subst t; infer_instance
  · exact (smoothFiberHomeomorph t ht).compactSpace

end WP.Geometry.ProjectiveNodal
