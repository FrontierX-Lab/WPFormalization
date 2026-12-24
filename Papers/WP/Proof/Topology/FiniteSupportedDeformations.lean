import Math.Topology.ClosedTailPasting

noncomputable section
open Set Topology unitInterval

namespace WP.Topology.FiniteSupportedDeformations

variable {X ι : Type*} [TopologicalSpace X]

/-- Compose finitely many jointly continuous deformations with the same
time parameter. The construction does not assume their supports disjoint. -/
def compose (H : ι → C(I × X, X)) : List ι → C(I × X, X) := fun l =>
  l.foldr (fun i F => ⟨fun p => H i (p.1, F p),
    (H i).continuous.comp (continuous_fst.prodMk F.continuous)⟩)
      ⟨Prod.snd, continuous_snd⟩

@[simp] theorem compose_nil (H : ι → C(I × X, X)) (p : I × X) :
    compose H [] p = p.2 := rfl

@[simp] theorem compose_cons (H : ι → C(I × X, X)) (i : ι) (l : List ι) (p : I × X) :
    compose H (i :: l) p = H i (p.1, compose H l p) := rfl

theorem compose_zero (H : ι → C(I × X, X)) (hzero : ∀ i p, H i (0, p) = p)
    (l : List ι) (p : X) : compose H l (0, p) = p := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [compose_cons, ih, hzero]

theorem compose_fixed (H : ι → C(I × X, X)) (U : ι → Set X)
    (hfix : ∀ i t p, p ∉ U i → H i (t, p) = p)
    (l : List ι) (t : I) (p : X) (hp : ∀ i ∈ l, p ∉ U i) : compose H l (t, p) = p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [compose_cons, ih (fun j hj => hp j (List.mem_cons_of_mem i hj))]
    exact hfix i t p (hp i (List.mem_cons_self))

theorem compose_one_avoids (H : ι → C(I × X, X)) (U : ι → Set X)
    (hone : ∀ i p, H i (1, p) ∉ U i)
    (hpreserve : ∀ i j, i ≠ j → ∀ t p, p ∉ U j → H i (t, p) ∉ U j)
    (l : List ι) (i : ι) (hi : i ∈ l) (p : X) : compose H l (1, p) ∉ U i := by
  induction l with
  | nil => simp only [List.not_mem_nil] at hi
  | cons j l ih =>
    rw [compose_cons]
    by_cases hji : j = i
    · subst j
      exact hone i _
    · apply hpreserve j i hji 1 _
      exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm hji))

end WP.Topology.FiniteSupportedDeformations
