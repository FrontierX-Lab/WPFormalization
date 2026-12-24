import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverPairClassification

/-! A pointwise bound on the second factorial count of the actual cap
candidates, by the native star sector and the two nesting orders. -/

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
local notation "D" => NativeCrossoverDisjointCandidates A hc T β X
local notation "N" => NativeCrossoverNestedCandidates A hc T β X
local notation "L" => crossoverCapLength g
local notation "S" s:max => nativeCrossoverPlanarLabels A hc T β X s

/-- The native simultaneous physical cut supplies an injection of all
distinct ordered cap pairs, preserving both original waist classes. -/
theorem native_crossover_factorial_le (hg : 17 ≤ g) (hL : L < 2*epsilon) :
    Fintype.card C * (Fintype.card C - 1) ≤ Fintype.card D + 2*Fintype.card N := by
  let R := (Finset.univ : Finset C).offDiag
  let U := D ⊕ (N ⊕ N)
  let read : U → Fin 2 → (A.model g n X).curves.Primitive
    | .inl d => d.2.2.val.val
    | .inr (.inl d) => d.2.2.2.val.val
    | .inr (.inr d) => d.2.2.2.val.val ∘ Fin.rev
  let γ (q : ↥R) (i : Fin 2) := (![q.val.1,q.val.2] : Fin 2 → C) i
  let waist (s : C) := s.2.2.val.val 0
  have hWitness (q : ↥R) : ∃ u : U, read u = waist ∘ γ q := by
    have hne := (Finset.mem_offDiag.mp q.property).2.2
    have hinj : Function.Injective (γ q) := by
      intro i j h
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      · rfl
    by_cases hNested : S (γ q 1) ⊂ S (γ q 0)
    · obtain ⟨d,hd⟩ := native_crossover_nested_candidate A hc T β X hg hL (γ q) hinj hNested
      refine ⟨.inr (.inl d),?_⟩
      change d.2.2.2.val.val = _
      rw [hd]
      rfl
    by_cases hRev : S (γ q 0) ⊂ S (γ q 1)
    · let s := γ q ∘ Fin.rev
      have hs : Function.Injective s := hinj.comp (Fin.revPerm.injective)
      have hNested' : S (s 1) ⊂ S (s 0) := hRev
      obtain ⟨d,hd⟩ := native_crossover_nested_candidate A hc T β X hg hL s hs hNested'
      refine ⟨.inr (.inr d),?_⟩
      change d.2.2.2.val.val ∘ Fin.rev = _
      rw [hd]
      funext i
      change waist (γ q i.rev.rev) = waist (γ q i)
      rw [Fin.rev_rev]
    have hFree : ¬ (S (γ q 0) ⊂ S (γ q 1) ∨ S (γ q 1) ⊂ S (γ q 0)) :=
      fun h => h.elim hRev hNested
    obtain ⟨d,hd⟩ := native_crossover_disjoint_candidate A hc T β X (by omega) hL (γ q) hinj hFree
    refine ⟨.inl d,?_⟩
    change d.2.2.val.val = _
    rw [hd]
    rfl
  choose f hf using hWitness
  have hi : Function.Injective f := by
    intro q q' h
    have hwaist := (hf q).symm.trans ((congrArg read h).trans (hf q'))
    have hInj : Function.Injective waist := native_crossover_waist_injective A hc T X (chosenSourceLift (A.model g n X).surface) (β X) (by omega)
    apply Subtype.ext
    exact Prod.ext (hInj (congrFun hwaist 0)) (hInj (congrFun hwaist 1))
  have hCard := Fintype.card_le_of_injective f hi
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  simpa only [R,U,Fintype.card_coe,Finset.offDiag_card,Finset.card_univ,Fintype.card_sum,
    two_mul] using hCard


variable {SB : SourceBundle A hc} (W₀ : WP.V5.Local.WPSource.ClassicalWPSource SB)
  (sourceLabels : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n Y).group)

/-- The same second factorial bound on the certified WP cut catalogues. -/
theorem native_crossover_factorial_le_on_wp_lift (hg : 17 ≤ g) (hL : L < 2 * epsilon) :
    let lift := chosenAmbientWPLift W₀ g n X
    let cap := Fintype.card (NativeCrossoverCandidatesAtLift A hc T X lift (sourceLabels X))
    cap * (cap - 1) ≤ Fintype.card (NativeCrossoverDisjointCandidatesAtLift A hc T X lift (sourceLabels X)) +
      2 * Fintype.card (NativeCrossoverNestedCandidatesAtLift A hc T X lift (sourceLabels X)) :=
  native_crossover_factorial_le A hc T sourceLabels X hg hL

end WP.V5.DenseCapCount
