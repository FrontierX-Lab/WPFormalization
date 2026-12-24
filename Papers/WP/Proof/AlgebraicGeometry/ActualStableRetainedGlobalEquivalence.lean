import Papers.WP.Proof.AlgebraicGeometry.ActualStableSectionAffineComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRetainedEquivalence

/-! The universal curve is the category of one-pointed stable curves over all
locally Noetherian tests, including arbitrary nonseparated bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver S g n
private abbrev W (g : ℕ) := StableCurveWithSection S g

variable {g : ℕ} (h : 2 < 2 * g)

namespace StableMarkedFamilyOver

private abbrev T := retainPoint h

variable (X : W g)

private abbrev I := X.family.base.affineOpens

private instance chartNoetherian (i : I X) : IsLocallyNoetherian (Spec Γ(X.family.base, i.val)) :=
  LocallyOfFiniteType.isLocallyNoetherian (stableAffineOpenBase i)

private abbrev restricted (i : I X) : W g := X.pull (stableAffineOpenBase i)

private instance (i : I X) : (restricted X i).family.base.IsSeparated :=
  inferInstanceAs (Spec Γ(X.family.base, i.val)).IsSeparated

private abbrev chart (i : I X) : M g 1 := (restricted X i).expandSection

private def recover (i : I X) : (T h).obj (chart X i) ⟶ X :=
  ((restricted X i).recoverSection h).hom ≫ X.pullMap (stableAffineOpenBase i)

private theorem recover_base (i : I X) : (recover h X i).val.baseMap = stableAffineOpenBase i :=
  Category.id_comp (stableAffineOpenBase i)

private instance (i : I X) : Mono (recover h X i) := by
  let _ : Mono (recover h X i).val.baseMap := by
    rw [recover_base]
    exact inferInstanceAs (Mono (stableAffineOpenBase i))
  exact StableCurveWithSection.mono_of_mono _

private theorem transition_exists {i j : I X} (f : i ⟶ j) :
    ∃ u : chart X i ⟶ chart X j, u.baseMap = stableAffineOpenBaseMap f ∧
      (T h).map u ≫ recover h X j = recover h X i := by
  obtain ⟨a,⟨ha,he⟩,_⟩ := StableCurveWithSection.lift_unique (recover h X i) (recover h X j)
    (stableAffineOpenBaseMap f)
    (by rw [recover_base, recover_base, stableAffineOpenBaseMap_fromSpec])
  obtain ⟨u,hu⟩ := (retainPoint_map_bijective h (F := chart X i) (G := chart X j)).2 a
  change (T h).map u = a at hu
  exact ⟨u,(congrArg (fun k => k.val.baseMap) hu).trans ha,by rw [hu,he]⟩

private def transition {i j : I X} (f : i ⟶ j) := (transition_exists h X f).choose

private theorem transition_recover {i j : I X} (f : i ⟶ j) :
    (T h).map (transition h X f) ≫ recover h X j = recover h X i :=
  (transition_exists h X f).choose_spec.2

/-- The local expansions and their canonical comparison maps constitute a
strictly functorial affine diagram of the original marked stable families. -/
def retainedExpansionDiagram : AffineStableDiagram X.family.ground g 1 where
  family i := (chart X i).family
  map f := transition h X f
  map_base f := (transition_exists h X f).choose_spec.1
  ident i := by
    apply (retainPoint_map_bijective h (F := chart X i) (G := chart X i)).1
    apply (cancel_mono (recover h X i)).mp
    change (T h).map (transition h X (𝟙 i)) ≫ _ = (T h).map (𝟙 (chart X i)) ≫ _
    rw [transition_recover, (T h).map_id, Category.id_comp]
  comp {i j k} f e := by
    apply (retainPoint_map_bijective h (F := chart X i) (G := chart X k)).1
    apply (cancel_mono (recover h X k)).mp
    change (T h).map (transition h X (f ≫ e)) ≫ _ =
      (T h).map (transition h X f ≫ transition h X e) ≫ _
    rw [transition_recover, Functor.map_comp, Category.assoc,
      transition_recover, transition_recover]

/-- The one-pointed family on the original test obtained by gluing the local expansions. -/
def retainedExpansion : M g 1 :=
  asTest X.family.ground (retainedExpansionDiagram h X).assemble

private abbrev incl (i : I X) : chart X i ⟶ retainedExpansion h X :=
  (retainedExpansionDiagram h X).inclusion i

private theorem transition_incl {i j : I X} (f : i ⟶ j) :
    transition h X f ≫ incl h X j = incl h X i :=
  (retainedExpansionDiagram h X).map_inclusion f

set_option maxRecDepth 6200 in
set_option maxHeartbeats 4200000 in
-- The common charts of the glued contraction are the contractions of the local expansions.
/-- The contraction of the glued expansion recovers the initial section above
the identity of its base, also when the initial section crosses a node. -/
theorem retainedExpansion_recovery :
    ∃ e : (T h).obj (retainedExpansion h X) ≅ X, e.hom.val.baseMap = 𝟙 X.family.base := by
  let Y := (T h).obj (retainedExpansion h X)
  let Z (i : I X) := (T h).obj (chart X i)
  have H := StableCurveWithSection.iso_of_common_affine X.family.ground
    Y.family.family X.family.family Y.point Y.section_eq X.point X.section_eq
    (fun i => (Z i).family.family) (fun i => (Z i).point) (fun i => (Z i).section_eq)
    (fun i => (T h).map (incl h X i)) (recover h X)
    (fun _ => rfl) (recover_base h X)
  have ht (i j : I X) (hij : i ≤ j) :
      ∃ k : Z i ⟶ Z j, k ≫ (T h).map (incl h X j) = (T h).map (incl h X i) ∧
        k ≫ recover h X j = recover h X i := by
    let f : i ⟶ j := homOfLE hij
    exact ⟨(T h).map (transition h X f),
      ((T h).map_comp _ _).symm.trans (congrArg (T h).map (transition_incl h X f)),
      transition_recover h X f⟩
  obtain ⟨e,he,_⟩ := H ht
  exact ⟨e,he⟩

/-- The contraction retaining the marked image represents the entire universal
curve over locally Noetherian tests. No separation assumption is imposed. -/
theorem retainPoint_isEquivalence : (retainPoint h).IsEquivalence where
  faithful := (retainPoint_fullyFaithful h).faithful
  full := (retainPoint_fullyFaithful h).full
  essSurj := ⟨fun X => ⟨retainedExpansion h X,⟨(retainedExpansion_recovery h X).choose⟩⟩⟩

/-- The equivalence is induced by the original functor of stabilizing contraction. -/
def retainedEquivalence : M g 1 ≌ W g :=
  letI := retainPoint_isEquivalence h
  (retainPoint h).asEquivalence

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
