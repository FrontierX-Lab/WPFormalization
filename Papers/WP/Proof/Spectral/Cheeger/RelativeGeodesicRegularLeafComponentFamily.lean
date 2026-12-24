import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRegularLeafParametrizations
import Mathlib.Topology.Connected.CardComponents

/-! Finite enumeration of the original smooth level components. -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "X" => Space Γ C

/-- The actual portion of the relative level represented by its chosen
connected component, inside the original cut carrier. -/
def relativeLevelComponentCarrier (L : Set X) (k : ConnectedComponents L) : Set X :=
  Subtype.val '' (ConnectedComponents.mk ⁻¹' {k})

theorem relativeLevelComponentCarrier_subset {L : Set X} (k : ConnectedComponents L) :
    relativeLevelComponentCarrier L k ⊆ L := by
  rintro _ ⟨p,_,rfl⟩
  exact p.property

private theorem relativeLevelComponentCarrier_disjoint (L : Set X) :
    Pairwise (fun i j : ConnectedComponents L =>
      Disjoint (relativeLevelComponentCarrier L i) (relativeLevelComponentCarrier L j)) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have he' : y = x := Subtype.ext he
  change ConnectedComponents.mk x = i at hx
  change ConnectedComponents.mk y = j at hy
  rw [he'] at hy
  exact hne (hx.symm.trans hy)

/-- Given the original smooth classification of each connected
component, enumerate the relative level as its finite disjoint family. -/
theorem exists_finite_original_level_family_of_component_records
    (L : Set X) [Finite (ConnectedComponents L)]
    (hClass : ∀ i : ConnectedComponents L,
      (∃ f : ClosedLoop X,
        f.Simple ∧ smoothClosedLoop Γ C f ∧ f.trace ⊆ relativeInterior Γ C ∧
        f.trace = relativeLevelComponentCarrier L i) ∨
      ∃ a : C(unitInterval, X), smoothProperArc Γ C a ∧ range a = relativeLevelComponentCarrier L i) :
    ∃ (n m : ℕ) (f : Fin n → ClosedLoop X) (a : Fin m → C(unitInterval, X)),
      (∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧ (f i).trace ⊆ relativeInterior Γ C) ∧
      (∀ j, smoothProperArc Γ C (a j)) ∧
      Pairwise (fun i j => Disjoint (f i).trace (f j).trace) ∧
      Pairwise (fun i j => Disjoint (range (a i)) (range (a j))) ∧
      (∀ i j, Disjoint (f i).trace (range (a j))) ∧
      L = (⋃ i, (f i).trace) ∪ ⋃ j, range (a j) := by
  classical
  let S₀ : Set (ConnectedComponents L) := {i | ∃ f : ClosedLoop X,
    f.Simple ∧ smoothClosedLoop Γ C f ∧ f.trace ⊆ relativeInterior Γ C ∧
    f.trace = relativeLevelComponentCarrier L i}
  let S₁ := S₀ᶜ
  letI : Fintype S₀ := Fintype.ofFinite _
  letI : Fintype S₁ := Fintype.ofFinite _
  let n := Fintype.card S₀
  let m := Fintype.card S₁
  let e₀ : Fin n ≃ S₀ := (Fintype.equivFin S₀).symm
  let e₁ : Fin m ≃ S₁ := (Fintype.equivFin S₁).symm
  have h₀ (i : Fin n) : ∃ f : ClosedLoop X, f.Simple ∧ smoothClosedLoop Γ C f ∧
      f.trace ⊆ relativeInterior Γ C ∧ f.trace = relativeLevelComponentCarrier L (e₀ i).val :=
    (e₀ i).property
  have h₁ (j : Fin m) : ∃ a : C(unitInterval,X),
      smoothProperArc Γ C a ∧ range a = relativeLevelComponentCarrier L (e₁ j).val :=
    (hClass (e₁ j).val).resolve_left (e₁ j).property
  choose f hf hfS hfI hfTrace using h₀
  choose a ha haTrace using h₁
  refine ⟨n,m,f,a,fun i => ⟨hf i,hfS i,hfI i⟩,ha,?_,?_,?_,?_⟩
  · intro i j hne
    rw [hfTrace i,hfTrace j]
    exact relativeLevelComponentCarrier_disjoint L
      ((Subtype.val_injective.comp e₀.injective).ne hne)
  · intro i j hne
    rw [haTrace i,haTrace j]
    exact relativeLevelComponentCarrier_disjoint L
      ((Subtype.val_injective.comp e₁.injective).ne hne)
  · intro i j
    rw [hfTrace i,haTrace j]
    apply relativeLevelComponentCarrier_disjoint L
    intro he
    exact (e₁ j).property (he ▸ (e₀ i).property)
  · apply Subset.antisymm
    · intro x hx
      let k := ConnectedComponents.mk (⟨x,hx⟩ : L)
      have hxK : x ∈ relativeLevelComponentCarrier L k := ⟨⟨x,hx⟩,rfl,rfl⟩
      by_cases hk : k ∈ S₀
      · apply mem_union_left
        let i : Fin n := e₀.symm ⟨k,hk⟩
        refine mem_iUnion.mpr ⟨i,?_⟩
        have hi : (e₀ i).val = k := congrArg Subtype.val (e₀.apply_symm_apply ⟨k,hk⟩)
        rwa [hfTrace i,hi]
      · apply mem_union_right
        let j : Fin m := e₁.symm ⟨k,hk⟩
        refine mem_iUnion.mpr ⟨j,?_⟩
        have hj : (e₁ j).val = k := congrArg Subtype.val (e₁.apply_symm_apply ⟨k,hk⟩)
        rwa [haTrace j,hj]
    · apply union_subset
      · apply iUnion_subset
        intro i
        rw [hfTrace i]
        exact relativeLevelComponentCarrier_subset _
      · apply iUnion_subset
        intro j
        rw [haTrace j]
        exact relativeLevelComponentCarrier_subset _

end WP.Spectral.RelativeGeodesic
