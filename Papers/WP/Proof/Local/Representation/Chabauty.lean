import Papers.WP.Proof.Local.Representation.PSLAction
import Mathlib.MeasureTheory.Measure.Map

/-! The genuine Chabauty (Fell) hit-open/miss-compact topology, rather than
Vietoris or global Hausdorff topology, on actual closed PSL₂ subgroups. -/

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set Topology MeasureTheory TopologicalSpace
namespace WP.V5.Local.Representation
open WP.V5.Local

/-- A state is only an actual closed subgroup; it has no supplied statistics. -/
structure SubgroupState where
  closedGroup : ClosedSubgroup PSL2

def SubgroupState.group (Γ : SubgroupState) : Subgroup PSL2 := Γ.closedGroup.toSubgroup

def hit (U : Set PSL2) : Set SubgroupState :=
  {Γ | ((Γ.group : Set PSL2) ∩ U).Nonempty}

def miss (K : Set PSL2) : Set SubgroupState :=
  {Γ | Disjoint (Γ.group : Set PSL2) K}

/-- The exact hit-open / miss-compact Chabauty subbasis. -/
def chabautySubbasis : Set (Set SubgroupState) :=
  {S | (∃ U : Set PSL2, IsOpen U ∧ S = hit U) ∨
    (∃ K : Set PSL2, IsCompact K ∧ S = miss K)}

instance chabautyTopology : TopologicalSpace SubgroupState :=
  TopologicalSpace.generateFrom chabautySubbasis

instance chabautyMeasurable : MeasurableSpace SubgroupState := borel SubgroupState
instance chabautyBorel : BorelSpace SubgroupState := ⟨rfl⟩

/-- Ordinary discrete torsion-free surface-group conditions. They do not assert
finite area, genus, local-limit existence or unimodularity. -/
def IsSurfaceGroup (Γ : SubgroupState) : Prop :=
  DiscreteTopology Γ.group ∧ WP.V5.Local.TorsionFree Γ.group

abbrev SurfaceGroup := {Γ : SubgroupState // IsSurfaceGroup Γ}

instance surfaceGroup_discrete (Γ : SurfaceGroup) : DiscreteTopology Γ.val.group := Γ.property.1

/-- An actual conjugation homeomorphism of the effective group. -/
def conjugationHomeomorph (h : PSL2) : PSL2 ≃ₜ PSL2 :=
  (Homeomorph.mulLeft h).trans (Homeomorph.mulRight h⁻¹)

/-- Moving the root frame by h replaces Γ with h⁻¹ Γ h. We use a comap, so no
image-closedness or arbitrary lift is hidden in the definition. -/
def frameConjugate (h : PSL2) (Γ : SubgroupState) : SubgroupState :=
  ⟨{ toSubgroup := Γ.group.comap (MulAut.conj h).toMonoidHom
     isClosed' := Γ.closedGroup.isClosed'.preimage (IsTopologicalGroup.continuous_conj h) }⟩

@[simp] theorem mem_frameConjugate (h a : PSL2) (Γ : SubgroupState) :
    a ∈ (frameConjugate h Γ).group ↔ h * a * h⁻¹ ∈ Γ.group := Iff.rfl

private theorem preimage_hit (h : PSL2) (U : Set PSL2) :
    frameConjugate h ⁻¹' hit U = hit (conjugationHomeomorph h '' U) := by
  ext Γ
  constructor
  · rintro ⟨a, ha, hU⟩
    exact ⟨h * a * h⁻¹, ha, a, hU, rfl⟩
  · rintro ⟨_, hΓ, a, hU, rfl⟩
    exact ⟨a, hΓ, hU⟩

private theorem preimage_miss (h : PSL2) (K : Set PSL2) :
    frameConjugate h ⁻¹' miss K = miss (conjugationHomeomorph h '' K) := by
  ext Γ
  simp only [Set.mem_preimage, miss, Set.mem_ofPred_eq, Set.disjoint_left]
  constructor
  · intro hd a ha
    rintro ⟨b, hb, rfl⟩
    exact hd (mem_frameConjugate h b Γ |>.mpr ha) hb
  · intro hd a ha hK
    exact hd (mem_frameConjugate h a Γ |>.mp ha) ⟨a, hK, rfl⟩

/-- Fixed-frame conjugation is continuous for the actual Chabauty topology. -/
theorem continuous_frameConjugate (h : PSL2) : Continuous (frameConjugate h) := by
  apply continuous_generateFrom_iff.mpr
  rintro S (⟨U, hU, rfl⟩ | ⟨K, hK, rfl⟩)
  · rw [preimage_hit]
    exact isOpen_generateFrom_of_mem (Or.inl
      ⟨conjugationHomeomorph h '' U, (conjugationHomeomorph h).isOpenMap U hU, rfl⟩)
  · rw [preimage_miss]
    exact isOpen_generateFrom_of_mem (Or.inr
      ⟨conjugationHomeomorph h '' K, hK.image (conjugationHomeomorph h).continuous, rfl⟩)

@[fun_prop] theorem measurable_frameConjugate (h : PSL2) : Measurable (frameConjugate h) :=
  (continuous_frameConjugate h).measurable

/-- Conjugation invariance is a property of an actual measure. The paper's law
must still prove this property; it is not an input field of a local-law model. -/
def IsConjugationInvariant (μ : Measure SubgroupState) : Prop :=
  ∀ h : PSL2, μ.map (frameConjugate h) = μ

end WP.V5.Local.Representation
