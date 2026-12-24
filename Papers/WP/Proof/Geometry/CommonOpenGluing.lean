import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas

/-! Gluing several spaces along the same explicitly identified open subspace.
The construction is the actual quotient of their topological disjoint union. -/

noncomputable section
namespace WP.Geometry.CommonOpenGluing

open Set Topology

variable {I X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
variable (e : I → S → X) (he : ∀ i, IsOpenEmbedding (e i))

def Rel (a b : I × X) : Prop := a = b ∨ ∃ s, e a.1 s = a.2 ∧ e b.1 s = b.2

def setoid : Setoid (I × X) where
  r := Rel e
  iseqv := ⟨fun _ => Or.inl rfl, fun {a b} h => by
    rcases h with h | ⟨s, ha, hb⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨s, hb, ha⟩, fun {a b c} hab hbc => by
    rcases hab with rfl | ⟨s, ha, hb⟩
    · exact hbc
    rcases hbc with rfl | ⟨t, hb', hc⟩
    · exact Or.inr ⟨s, ha, hb⟩
    have hst : s = t := (he b.1).injective (hb.trans hb'.symm)
    subst t
    exact Or.inr ⟨s, ha, hc⟩⟩

/-- The index set is discrete, so this is the topological disjoint union of the copies of X. -/
local instance instTopologicalSpace_wPFormalization : TopologicalSpace I := ⊥
local instance instDiscreteTopology_wPFormalization : DiscreteTopology I := ⟨rfl⟩

def Glued := Quotient (setoid e he)

instance : TopologicalSpace (Glued e he) :=
  inferInstanceAs (TopologicalSpace (Quotient (setoid e he)))

def inclusion (i : I) (x : X) : Glued e he := Quotient.mk (setoid e he) (i, x)

theorem inclusion_eq_iff (i j : I) (x y : X) :
    inclusion e he i x = inclusion e he j y ↔
      (i = j ∧ x = y) ∨ ∃ s, e i s = x ∧ e j s = y := by
  change Quotient.mk (setoid e he) (i, x) = Quotient.mk (setoid e he) (j, y) ↔ _
  rw [Quotient.eq]
  exact or_congr (Iff.of_eq (Prod.mk.injEq i x j y)) Iff.rfl

theorem inclusion_injective (i : I) : Function.Injective (inclusion e he i) := by
  intro x y h
  rcases (inclusion_eq_iff e he i i x y).mp h with ⟨_, h⟩ | ⟨s, hx, hy⟩
  · exact h
  · exact hx.symm.trans hy

theorem inclusion_cover (p : Glued e he) : ∃ i x, inclusion e he i x = p := by
  induction p using Quotient.inductionOn with | h p => exact ⟨p.1, p.2, rfl⟩

theorem continuous_inclusion (i : I) : Continuous (inclusion e he i) :=
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

theorem inclusion_common (i j : I) (s : S) :
    inclusion e he i (e i s) = inclusion e he j (e j s) :=
  (inclusion_eq_iff e he i j _ _).mpr (Or.inr ⟨s, rfl, rfl⟩)

theorem inclusion_preimage_image_ne (i j : I) (hij : i ≠ j) (U : Set X) :
    (inclusion e he j) ⁻¹' (inclusion e he i '' U) = e j '' (e i ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    rcases (inclusion_eq_iff e he i j y x).mp h with ⟨hij', _⟩ | ⟨s, hs, hx⟩
    · exact (hij hij').elim
    · exact ⟨s, by change e i s ∈ U; rwa [hs], hx⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨e i s, hs, inclusion_common e he i j s⟩

theorem inclusion_isOpenMap (i : I) : IsOpenMap (inclusion e he i) := by
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  apply isOpen_prod_iff.mpr
  intro j x hp
  have ho : IsOpen ((inclusion e he j) ⁻¹' (inclusion e he i '' U)) := by
    by_cases hi : i = j
    · subst i
      rw [Set.preimage_image_eq _ (inclusion_injective e he j)]
      exact hU
    · rw [inclusion_preimage_image_ne e he i j hi]
      exact (he j).isOpenMap _ (hU.preimage (he i).continuous)
  refine ⟨{j}, (inclusion e he j) ⁻¹' (inclusion e he i '' U),
    isOpen_discrete _, ho, rfl, hp, ?_⟩
  rintro ⟨k, y⟩ ⟨hk, hy⟩
  have hk' : k = j := hk
  subst k
  exact hy

theorem inclusion_isOpenEmbedding (i : I) : IsOpenEmbedding (inclusion e he i) :=
  .of_continuous_injective_isOpenMap (continuous_inclusion e he i)
    (inclusion_injective e he i) (inclusion_isOpenMap e he i)

def descend {Y : Type*} (f : I → X → Y)
    (hf : ∀ i j s, f i (e i s) = f j (e j s)) : Glued e he → Y :=
  Quotient.lift (fun p => f p.1 p.2) (by
    intro a b h
    rcases h with rfl | ⟨s, ha, hb⟩
    · rfl
    · rw [← ha, ← hb]
      exact hf a.1 b.1 s)

@[simp] theorem descend_inclusion {Y : Type*} (f : I → X → Y)
    (hf : ∀ i j s, f i (e i s) = f j (e j s)) (i : I) (x : X) :
    descend e he f hf (inclusion e he i x) = f i x := rfl

theorem continuous_descend {Y : Type*} [TopologicalSpace Y] (f : I → X → Y)
    (hf : ∀ i j s, f i (e i s) = f j (e j s)) (hc : ∀ i, Continuous (f i)) :
    Continuous (descend e he f hf) :=
  (continuous_prod_of_discrete_left.mpr hc).quotient_lift _

end WP.Geometry.CommonOpenGluing
