import Papers.WP.Proof.AlgebraicGeometry.ActualRationalChainTriple

/-! Component stability of the five-marked two-conic product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineRigidity
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {K : Type} [Field K]

local notation "C" => IrreducibleComponent X

theorem chain_open_triples [Finite (IrreducibleComponent X)] [ConnectedSpace ↥X]
    (s : Fin 5 → (Spec (CommRingCat.of K) ⟶ X)) (z : Spec (CommRingCat.of K))
    (hs : Function.Injective (fun i => s i z))
    (S T P Q : Set X) (ho : IsOpen S) (ht : IsOpen T) (hp : IsOpen P) (hq : IsOpen Q)
    (hP : IsPreirreducible P) (hQ : IsPreirreducible Q) (hM : IsPreirreducible (S ∩ T))
    (hp' : P ⊆ S) (hq' : Q ⊆ T) (hc : ∀ x, x ∈ S ∨ x ∈ T)
    (h₀ : s 0 z ∈ P) (h₁ : s 1 z ∈ P) (h₂ : s 2 z ∈ S ∩ T)
    (h₃ : s 3 z ∈ Q) (h₄ : s 4 z ∈ Q)
    (hl : ∀ Z : C, (∀ x ∈ Z.val, x ∉ T) → (Z.val ∩ P).Nonempty)
    (hr : ∀ Z : C, (∀ x ∈ Z.val, x ∉ S) → (Z.val ∩ Q).Nonempty) :
    ∀ Z : C, Triple s Z := by
  obtain ⟨A, hA, ha⟩ := unique_component P hp ⟨⟨_, h₀⟩, hP⟩
  obtain ⟨B, hB, hb⟩ := unique_component Q hq ⟨⟨_, h₃⟩, hQ⟩
  obtain ⟨M, hm, hmid⟩ := unique_component (S ∩ T) (ho.inter ht) ⟨⟨_, h₂⟩, hM⟩
  have cross (Z : C) (x y : X) (hx : x ∈ Z.val) (hy : y ∈ Z.val) (hxs : x ∈ S) (hyt : y ∈ T) :
      Z = M := hmid Z (Z.property.1.2 S T ho ht ⟨x, hx, hxs⟩ ⟨y, hy, hyt⟩)
  have hcov (Z : C) : Z = A ∨ Z = B ∨ Z = M := by
    by_cases e : Z = M
    · exact .inr (.inr e)
    by_cases f : ∃ x ∈ Z.val, x ∈ S
    · obtain ⟨x, hx, hx'⟩ := f
      exact .inl (ha Z (hl Z fun y hy hy' => e (cross Z x y hx hy hx' hy')))
    exact .inr (.inl (hb Z (hr Z fun y hy hy' => f ⟨y, hy, hy'⟩)))
  have hdis : A ≠ M → B ≠ M → Disjoint A.val B.val := by
    intro e f
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hc x with h | h
    · exact f (cross B x _ hy (hB h₃) h (hq' h₃))
    exact e (cross A _ x (hA h₀) hx (hp' h₀) h)
  exact chain_triples s A B M hcov hdis z hs
    (fun Z => ⟨fun h => ha Z ⟨_, h, h₀⟩, fun e => e.symm ▸ hA h₀⟩)
    (fun Z => ⟨fun h => ha Z ⟨_, h, h₁⟩, fun e => e.symm ▸ hA h₁⟩)
    (fun Z => ⟨fun h => hmid Z ⟨_, h, h₂⟩, fun e => e.symm ▸ hm h₂⟩)
    (fun Z => ⟨fun h => hb Z ⟨_, h, h₃⟩, fun e => e.symm ▸ hB h₃⟩)
    (fun Z => ⟨fun h => hb Z ⟨_, h, h₄⟩, fun e => e.symm ▸ hB h₄⟩)

theorem finite_of_triples [IsAlgClosed K] [IsReduced X] [ConnectedSpace ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) (f : PrestableFieldFibre q 0)
    (s : Fin 5 → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ i, s i ≫ q = 𝟙 _)
    (ht : ∀ Z : C, Triple s Z) : Finite (MarkedFamilyIso q q s s) := by
  refine RationalTree.finite_of_component_stability f ?_ hs
  intro Z hZ
  obtain ⟨j, hj, he, hr⟩ := actualGenusZero_closedComponent_exists_line q f Z hZ
  exact ⟨j, hj, he, hr, triple_card s ⟨Z, hZ⟩ (ht _) j hr⟩

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
