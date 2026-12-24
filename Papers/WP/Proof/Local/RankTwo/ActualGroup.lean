import Papers.WP.Proof.Local.Representation.QuotientArea

/-! The actual two-generator subgroup of the original actual PSL group.
No freely chosen rank-two group or representation substitutes for it. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.RankTwo
open WP.V5.Local WP.V5.Local.Representation
variable (Gamma : SurfaceGroup) (u v : Deck Gamma)

def twoGeneratorGroup : Subgroup PSL2 := Subgroup.closure ({(u : PSL2), (v : PSL2)} : Set PSL2)

theorem twoGenerator_le : twoGeneratorGroup Gamma u v ≤ Gamma.val.group := by
  apply (Subgroup.closure_le Gamma.val.group).2
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg
  · exact u.property
  · have he : g = (v : PSL2) := Set.mem_singleton_iff.mp hg
    exact he.symm ▸ v.property

theorem twoGenerator_discrete : DiscreteTopology (twoGeneratorGroup Gamma u v) :=
  DiscreteTopology.of_subset (s := (Gamma.val.group : Set PSL2)) Gamma.property.1
    (twoGenerator_le Gamma u v)

theorem twoGenerator_torsionFree : TorsionFree (twoGeneratorGroup Gamma u v) := by
  intro a m hm hp
  let b : Deck Gamma := ⟨a.val, twoGenerator_le Gamma u v a.property⟩
  have hb : b ^ m = 1 := Subtype.ext (congrArg (fun c : twoGeneratorGroup Gamma u v => c.val) hp)
  have he := Gamma.property.2 b m hm hb
  exact Subtype.ext (congrArg (fun c : Deck Gamma => c.val) he)

def twoGeneratorSurface : SurfaceGroup := by
  let := twoGenerator_discrete Gamma u v
  exact ⟨⟨{ toSubgroup := twoGeneratorGroup Gamma u v
            isClosed' := Subgroup.isClosed_of_discreteTopology }⟩,
    twoGenerator_discrete Gamma u v, twoGenerator_torsionFree Gamma u v⟩

@[simp] theorem twoGeneratorSurface_group :
    (twoGeneratorSurface Gamma u v).val.group = twoGeneratorGroup Gamma u v := rfl

def leftGenerator : Deck (twoGeneratorSurface Gamma u v) :=
  ⟨u.val, Subgroup.subset_closure (by simp)⟩
def rightGenerator : Deck (twoGeneratorSurface Gamma u v) :=
  ⟨v.val, Subgroup.subset_closure (by simp)⟩

theorem generators_generate :
    Subgroup.closure ({leftGenerator Gamma u v, rightGenerator Gamma u v} :
      Set (Deck (twoGeneratorSurface Gamma u v))) = ⊤ := by
  let K := Subgroup.closure ({leftGenerator Gamma u v, rightGenerator Gamma u v} :
    Set (Deck (twoGeneratorSurface Gamma u v)))
  apply top_unique
  intro x hx
  exact Subgroup.closure_induction
    (p := fun g hg => (⟨g, hg⟩ : Deck (twoGeneratorSurface Gamma u v)) ∈ K)
    (by
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · apply Subgroup.subset_closure
        exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext rfl))
      · have he : g = (v : PSL2) := Set.mem_singleton_iff.mp hg
        subst g
        apply Subgroup.subset_closure
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Subtype.ext rfl))))
    K.one_mem
    (fun _ _ _ _ hx hy => K.mul_mem hx hy)
    (fun _ _ hx => K.inv_mem hx)
    x.property

theorem generators_noncommute (hn : ¬Commute u v) :
    ¬Commute (leftGenerator Gamma u v) (rightGenerator Gamma u v) := by
  intro he
  apply hn
  change u*v = v*u
  exact Subtype.ext (congrArg (fun g : Deck (twoGeneratorSurface Gamma u v) => (g : PSL2)) he.eq)

/-- Literal inclusion of this same two-generator subgroup into the original
actual deck group. It does not choose a representation. -/
def includeOriginal : Deck (twoGeneratorSurface Gamma u v) →* Deck Gamma :=
  Subgroup.inclusion (twoGenerator_le Gamma u v)

@[simp] theorem includeOriginal_val (g : Deck (twoGeneratorSurface Gamma u v)) :
    (includeOriginal Gamma u v g : PSL2) = (g : PSL2) := rfl

@[simp] theorem includeOriginal_left : includeOriginal Gamma u v (leftGenerator Gamma u v) = u := rfl
@[simp] theorem includeOriginal_right : includeOriginal Gamma u v (rightGenerator Gamma u v) = v := rfl


end WP.V5.Local.RankTwo
