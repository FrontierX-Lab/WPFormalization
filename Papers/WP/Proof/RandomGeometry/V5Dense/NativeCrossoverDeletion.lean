import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverPairClassification

/-! Delete the actual failed-cap flags and both endpoints of each
strict nesting pair from the very native catalogue used by P.2. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicThin WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (X : G.Moduli g n (fun _=>0))
local notation "C" => NativeCrossoverCandidates A hc T β X
local notation "N" => NativeCrossoverNestedCandidates A hc T β X
local notation "S" s:max => nativeCrossoverPlanarLabels A hc T β X s
local notation "L" => crossoverCapLength g

/-- The original physical nested pairs, always recorded outer first. -/
def nativeCrossoverNestedPairs : Finset (C × C) :=
  Finset.univ.filter (fun q => S q.2 ⊂ S q.1)

theorem native_crossover_nested_pairs_le (hg : 17 ≤ g) (hL : L < 2*epsilon) :
    (nativeCrossoverNestedPairs A hc T β X).card ≤ Fintype.card N := by
  let R := nativeCrossoverNestedPairs A hc T β X
  let waist (s : C) := s.2.2.val.val 0
  have hInput : Function.Injective waist := native_crossover_waist_injective A hc T X (chosenSourceLift (A.model g n X).surface) (β X) (by omega)
  have hWitness (q : ↥R) : ∃ v : N, v.2.2.2.val.val = ![waist q.val.1,waist q.val.2] := by
    have hNested := (Finset.mem_filter.mp q.property).2
    have hne : q.val.1 ≠ q.val.2 := fun h =>
      (Finset.ssubset_iff_subset_ne.mp hNested).2
        (congrArg (nativeCrossoverPlanarLabels A hc T β X) h.symm)
    let s : Fin 2 → C := ![q.val.1,q.val.2]
    have hs : Function.Injective s := by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    obtain ⟨d,hd⟩ := native_crossover_nested_candidate A hc T β X hg hL s hs hNested
    refine ⟨d,?_⟩
    rw [hd]
    funext i
    fin_cases i <;> rfl
  choose f hf using hWitness
  have hi : Function.Injective f := by
    intro q q' h
    have he := (hf q).symm.trans ((congrArg (fun d : N => d.2.2.2.val.val) h).trans (hf q'))
    exact Subtype.ext (Prod.ext (hInput (congrFun he 0)) (hInput (congrFun he 1)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

/-- Precisely the marked native candidates rejected by the cutoff test. -/
def nativeCrossoverFailures (bad : C → Prop) : Finset C :=
  Finset.univ.filter bad

/-- Keep the original accepted candidates, removing both ends of every
actual nesting pair. -/
def nativeCrossoverGood (bad : C → Prop) : Finset C :=
  let R := nativeCrossoverNestedPairs A hc T β X
  ((Finset.univ : Finset C) \ (R.image Prod.fst ∪ R.image Prod.snd)) \
    nativeCrossoverFailures A hc T β X bad

theorem native_crossover_good_card_lower (bad : C → Prop) (hg : 17 ≤ g) (hL : L < 2*epsilon) :
    Fintype.card C ≤ (nativeCrossoverGood A hc T β X bad).card +
      (nativeCrossoverFailures A hc T β X bad).card + 2*Fintype.card N := by
  let R := nativeCrossoverNestedPairs A hc T β X
  let E := R.image Prod.fst ∪ R.image Prod.snd
  let A₀ := (Finset.univ : Finset C) \ E
  have h₀ : Fintype.card C ≤ A₀.card + E.card := by
    rw [←Finset.card_univ (α := C)]
    exact Finset.card_le_card_sdiff_add_card
  have h₁ : A₀.card ≤ (nativeCrossoverGood A hc T β X bad).card +
      (nativeCrossoverFailures A hc T β X bad).card := Finset.card_le_card_sdiff_add_card
  have h₂ : E.card ≤ 2*R.card := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  exact h₀.trans (add_le_add h₁ (h₂.trans (Nat.mul_le_mul_left _
    (native_crossover_nested_pairs_le A hc T β X hg hL))))

theorem native_crossover_good_accepts (bad : C → Prop)
    {s : C} (hs : s ∈ nativeCrossoverGood A hc T β X bad) : ¬bad s := by
  have hNo := (Finset.mem_sdiff.mp hs).2
  exact fun hb => hNo (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)

theorem native_crossover_good_incomparable (bad : C → Prop)
    {s t : C} (hs : s ∈ nativeCrossoverGood A hc T β X bad)
    (_ht : t ∈ nativeCrossoverGood A hc T β X bad) :
    ¬ (S s ⊂ S t ∨ S t ⊂ S s) := by
  have hNo := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).2
  let R := nativeCrossoverNestedPairs A hc T β X
  have h₀ : ¬ S s ⊂ S t := fun h =>
    hNo (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd
      (show (t,s) ∈ R from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  have h₁ : ¬ S t ⊂ S s := fun h =>
    hNo (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst
      (show (s,t) ∈ R from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  exact fun h => h.elim h₀ h₁

end WP.V5.DenseCapCount
