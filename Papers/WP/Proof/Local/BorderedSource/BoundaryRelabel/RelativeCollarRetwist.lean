import Papers.WP.Proof.Topology.PlanarRelativeJordanChange
import Mathlib.Topology.Instances.AddCircle.Real

/-! Change the original arclength phase at the inner edge of each
prescribed collar, while fixing its outer edge and the whole exterior. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set
open scoped unitInterval

namespace WP.Topology

/-- A real phase shift at the actual circumference, interpolated to zero
on the fixed outer circle. -/
def relativeCollarRetwist (L u : ℝ) : AddCircle L × unitInterval ≃ₜ AddCircle L × unitInterval where
  toFun p := (p.1 + ((u * (1-p.2.val) : ℝ) : AddCircle L),p.2)
  invFun p := (p.1 - ((u * (1-p.2.val) : ℝ) : AddCircle L),p.2)
  left_inv p := Prod.ext (add_sub_cancel_right p.1 _) rfl
  right_inv p := Prod.ext (sub_add_cancel p.1 _) rfl
  continuous_toFun := by
    have h : Continuous (fun p : AddCircle L × unitInterval => (u * (1-p.2.val) : ℝ)) :=
      continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
    exact (continuous_fst.add ((AddCircle.continuous_mk' L).comp h)).prodMk continuous_snd
  continuous_invFun := by
    have h : Continuous (fun p : AddCircle L × unitInterval => (u * (1-p.2.val) : ℝ)) :=
      continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
    exact (continuous_fst.sub ((AddCircle.continuous_mk' L).comp h)).prodMk continuous_snd

@[simp] theorem relativeCollarRetwist_inner (L u : ℝ) (z : AddCircle L) :
    relativeCollarRetwist L u (z,0) = (z + (u : AddCircle L),0) := by
  simp [relativeCollarRetwist]

@[simp] theorem relativeCollarRetwist_outer (L u : ℝ) (z : AddCircle L) :
    relativeCollarRetwist L u (z,1) = (z,1) := by
  simp [relativeCollarRetwist]

/-- Disjoint labelled collars on an actual piece admit all the
independent arclength shifts, while the original exterior stays fixed. -/
theorem exists_relativeCollarRetwists
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (L u : ι → ℝ) (A : ι → Set X) (W : Set X)
    (hA : ∀ i, IsClosed (A i)) (hW : IsClosed W)
    (hDisjoint : Pairwise fun i j => Disjoint (A i) (A j))
    (hCover : W ∪ (⋃ i, A i) = univ)
    (c : ∀ i : ι, AddCircle (L i) × unitInterval ≃ₜ A i)
    (hOuter : ∀ i (p : A i), p.val ∈ W → ((c i).symm p).2 = 1) :
    ∃ G : X ≃ₜ X, (∀ x ∈ W, G x = x) ∧
      ∀ (i : ι) (p : AddCircle (L i) × unitInterval),
        G (c i p).val = (c i (relativeCollarRetwist (L i) (u i) p)).val := by
  classical
  let D (i : Option ι) : Set X :=
    match i with
    | none => W
    | some j => A j
  let E (i : Option ι) : D i ≃ₜ D i :=
    match i with
    | none => Homeomorph.refl W
    | some j => (c j).symm.trans ((relativeCollarRetwist (L j) (u j)).trans (c j))
  have hClosed (i : Option ι) : IsClosed (D i) := by
    cases i with
    | none => exact hW
    | some j => exact hA j
  have hAll : (⋃ i, D i) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ W ∪ (⋃ i, A i) := hCover.symm ▸ mem_univ x
    rcases hx with h | h
    · exact mem_iUnion.mpr ⟨none,h⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨some i,hi⟩
  have hFix (i : ι) (p : A i) (hp : p.val ∈ W) : E (some i) p = p := by
    let z := (c i).symm p
    have hz : z.2 = 1 := hOuter i p hp
    have h : relativeCollarRetwist (L i) (u i) z = z := by
      obtain ⟨q,d⟩ := z
      have hd : d = 1 := hz
      subst d
      exact relativeCollarRetwist_outer _ _ _
    change c i (relativeCollarRetwist (L i) (u i) z) = p
    rw [h,(c i).apply_symm_apply]
  have hFixInv (i : ι) (p : A i) (hp : p.val ∈ W) : (E (some i)).symm p = p := by
    apply (E (some i)).injective
    rw [Homeomorph.apply_symm_apply,hFix i p hp]
  have hF (i j : Option ι) (x : X) (hi : x ∈ D i) (hj : x ∈ D j) :
      (E i ⟨x,hi⟩ : X) = (E j ⟨x,hj⟩ : X) := by
    cases i <;> cases j
    · rfl
    · exact (congrArg Subtype.val (hFix _ ⟨x,hj⟩ hi)).symm
    · exact congrArg Subtype.val (hFix _ ⟨x,hi⟩ hj)
    · rename_i i j
      by_cases he : i = j
      · subst j
        rfl
      · exact (Set.disjoint_left.mp (hDisjoint he) hi hj).elim
  have hR (i j : Option ι) (x : X) (hi : x ∈ D i) (hj : x ∈ D j) :
      ((E i).symm ⟨x,hi⟩ : X) = ((E j).symm ⟨x,hj⟩ : X) := by
    cases i <;> cases j
    · rfl
    · exact (congrArg Subtype.val (hFixInv _ ⟨x,hj⟩ hi)).symm
    · exact congrArg Subtype.val (hFixInv _ ⟨x,hi⟩ hj)
    · rename_i i j
      by_cases he : i = j
      · subst j
        rfl
      · exact (Set.disjoint_left.mp (hDisjoint he) hi hj).elim
  obtain ⟨G,hG⟩ := PlanarRelativeJordanChange.glue_closed_homeomorphs D D hClosed hClosed
    hAll hAll E hF hR
  refine ⟨G,fun x hx => hG none ⟨x,hx⟩,fun i p => ?_⟩
  rw [hG (some i) (c i p)]
  change (c i (relativeCollarRetwist (L i) (u i) ((c i).symm (c i p)))).val = _
  rw [Homeomorph.symm_apply_apply]

/-- The collar changes form one continuous isotopy, with the original
exterior fixed and the exact real phase throughout the isotopy. -/
theorem exists_relativeCollarRetwist_isotopy
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (L u : ι → ℝ) (A : ι → Set X) (W : Set X)
    (hA : ∀ i, IsClosed (A i)) (hW : IsClosed W)
    (hDisjoint : Pairwise fun i j => Disjoint (A i) (A j))
    (hCover : W ∪ (⋃ i, A i) = univ)
    (c : ∀ i : ι, AddCircle (L i) × unitInterval ≃ₜ A i)
    (hOuter : ∀ i (p : A i), p.val ∈ W → ((c i).symm p).2 = 1) :
    ∃ H : unitInterval → X ≃ₜ X,
      Continuous (fun p : unitInterval × X => H p.1 p.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t x, x ∈ W → H t x = x) ∧
      ∀ (t : unitInterval) (i : ι) (p : AddCircle (L i) × unitInterval),
        H t (c i p).val = (c i (relativeCollarRetwist (L i) (t.val * u i) p)).val := by
  classical
  choose H hFix hChange using fun t : unitInterval =>
    exists_relativeCollarRetwists L (fun i => t.val * u i) A W hA hW hDisjoint hCover c hOuter
  refine ⟨H,?_,?_,hFix,hChange⟩
  · let cover (i : Option ι) : Set (unitInterval × X) :=
      univ ×ˢ (match i with | none => W | some j => A j)
    have hClosed (i : Option ι) : IsClosed (cover i) := by
      cases i with
      | none => exact isClosed_univ.prod hW
      | some j => exact isClosed_univ.prod (hA j)
    have hAll : (⋃ i, cover i) = univ := by
      apply eq_univ_of_forall
      rintro ⟨t,x⟩
      have hx : x ∈ W ∪ (⋃ i, A i) := hCover.symm ▸ mem_univ x
      rcases hx with h | h
      · exact mem_iUnion.mpr ⟨none,mem_univ _,h⟩
      · obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨some i,mem_univ _,hi⟩
    have hOn : ∀ i, ContinuousOn (fun p : unitInterval × X => H p.1 p.2) (cover i) := by
      intro i
      rw [continuousOn_iff_continuous_domRestrict]
      cases i with
      | none =>
          have he : (fun p : cover none => H p.val.1 p.val.2) = fun p => p.val.2 :=
            funext fun p => hFix p.val.1 p.val.2 p.property.2
          change Continuous (fun p : cover none => H p.val.1 p.val.2)
          rw [he]
          exact continuous_snd.comp continuous_subtype_val
      | some j =>
          let E (p : cover (some j)) : AddCircle (L j) × unitInterval :=
            (c j).symm ⟨p.val.2,p.property.2⟩
          have hE : Continuous E :=
            (c j).symm.continuous.comp
              ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
          let a (p : cover (some j)) : ℝ := p.val.1.val * u j * (1 - (E p).2.val)
          have ha : Continuous a :=
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
              continuous_const).mul (continuous_const.sub (continuous_subtype_val.comp hE.snd))
          let G (p : cover (some j)) : AddCircle (L j) × unitInterval :=
            ((E p).1 + (a p : AddCircle (L j)),(E p).2)
          have hG : Continuous G :=
            (hE.fst.add ((AddCircle.continuous_mk' (L j)).comp ha)).prodMk hE.snd
          have he : (fun p : cover (some j) => H p.val.1 p.val.2) =
              fun p => (c j (G p)).val := by
            funext p
            have hx : (c j (E p)).val = p.val.2 := congrArg Subtype.val
              ((c j).apply_symm_apply ⟨p.val.2,p.property.2⟩)
            rw [← hx]
            exact hChange p.val.1 j (E p)
          change Continuous (fun p : cover (some j) => H p.val.1 p.val.2)
          rw [he]
          exact continuous_subtype_val.comp ((c j).continuous.comp hG)
    have hc := (locallyFinite_of_finite cover).continuousOn_iUnion hClosed hOn
    rwa [hAll,continuousOn_univ] at hc
  · intro x
    have hx : x ∈ W ∪ (⋃ i, A i) := hCover.symm ▸ mem_univ x
    rcases hx with h | h
    · exact hFix 0 x h
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨p,hp⟩ := (c i).surjective ⟨x,hi⟩
      have he : relativeCollarRetwist (L i) (0 : ℝ) p = p := by
        apply Prod.ext
        · change p.1 + ((0 * (1-p.2.val) : ℝ) : AddCircle (L i)) = p.1
          simp
        · rfl
      have hVal : (c i p).val = x := congrArg Subtype.val hp
      have hStep := hChange 0 i p
      have hZero : (0 : unitInterval).val = (0 : ℝ) := rfl
      rw [hZero,zero_mul,he,hVal] at hStep
      exact hStep

#print axioms relativeCollarRetwist_inner
#print axioms exists_relativeCollarRetwists
#print axioms exists_relativeCollarRetwist_isotopy

end WP.Topology
