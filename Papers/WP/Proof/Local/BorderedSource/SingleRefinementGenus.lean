import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus

/-! The two fine sides of a single separating refinement of an actual
genus-zero chamber both have genus zero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
open Set
open scoped UpperHalfPlane MatrixGroups Topology Classical BigOperators

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {n r k : ℕ} (f : Fin r → Classes.Primitive Δ) (hi : Function.Injective f)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (f i)).axis)
    (Ico 0 (Classes.length Δ (f i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (f i)) (Classes.trace Δ (f j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (ι : Fin k ↪ Fin r)
local notation "Fine" => cutData Δ f hi hs hd hf β
local notation "Coarse" => cutData Δ (f ∘ ι) (hi.comp ι.injective)
  (fun i : Fin k => hs (ι i)) (fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ f hi hs hd hf β ι

/-- After cutting one additional separating geodesic inside this actual
planar component, both physical resulting components remain planar. -/
theorem native_single_refinement_genus_zero
    (j : Fin r) (hOnly : ∀ i : Fin r, i ∉ range ι ↔ i = j)
    (hSep : (Fine).edgeVertex (j,0) ≠ (Fine).edgeVertex (j,1))
    (hGenus : (Coarse).genus (parent ((Fine).edgeVertex (j,0))) = 0) :
    (Fine).genus ((Fine).edgeVertex (j,0)) = 0 ∧ (Fine).genus ((Fine).edgeVertex (j,1)) = 0 := by
  let a := (Fine).edgeVertex (j,0)
  let b := (Fine).edgeVertex (j,1)
  let w := parent a
  let U := (Finset.univ : Finset (Fin (Fine).components)).filter (fun i => parent i = w)
  let I := (Finset.univ : Finset (Fin r)).filter
    (fun i => i ∉ range ι ∧ parent ((Fine).edgeVertex (i,0)) = w)
  let Step := fun x y : Fin (Fine).components => ∃ i : Fin r, i ∉ range ι ∧
    ∃ e e' : Fin 2, (Fine).edgeVertex (i,e) = x ∧ (Fine).edgeVertex (i,e') = y
  have hJ : j ∉ range ι := (hOnly j).mpr rfl
  have hPath (v : Fin (Fine).components) : parent a = parent v ↔ Relation.ReflTransGen Step a v :=
    native_ordered_coarse_parent_eq_iff Δ f hi hs hd hf β ι a v
  have hw (e : Fin 2) : (Fine).edgeVertex (j,e) = a ∨ (Fine).edgeVertex (j,e) = b := by
    fin_cases e
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb : parent a = parent b := (hPath b).mpr (.single ⟨j,hJ,0,1,rfl,rfl⟩)
  have hU : U = {a,b} := by
    ext v
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hv
      have hp : Relation.ReflTransGen Step a v := (hPath v).mp hv.symm
      cases hp with
      | refl => exact Or.inl rfl
      | tail _ hStep =>
          obtain ⟨i,hiOmit,_,e',_,he'⟩ := hStep
          have hiJ := (hOnly i).mp hiOmit
          subst i
          exact he' ▸ hw e'
    · rintro (rfl | rfl)
      · rfl
      · exact hb.symm
  have hI : I = {j} := by
    ext i
    simp only [I,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [hOnly]
    exact ⟨And.left,fun h => ⟨h,h ▸ rfl⟩⟩
  have hG := native_ordered_coarse_chamber_genus Δ f hi hs hd hf β ι w
  change (∑ v ∈ U, (Fine).genus v) + I.card + 1 = U.card + (Coarse).genus w at hG
  have hNot : a ∉ ({b} : Finset (Fin (Fine).components)) := by
    rwa [Finset.mem_singleton]
  rw [hU,hI,Finset.sum_insert hNot,Finset.sum_singleton,Finset.card_insert_of_notMem hNot,
    Finset.card_singleton,Finset.card_singleton,hGenus] at hG
  change (Fine).genus a = 0 ∧ (Fine).genus b = 0
  omega

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
