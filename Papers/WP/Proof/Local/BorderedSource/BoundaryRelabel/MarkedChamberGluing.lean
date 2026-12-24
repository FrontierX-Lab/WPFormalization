import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut
import Mathlib.Topology.ContinuousMap.Algebra

/-! A continuous family of actual compatible side holonomies glues
through the original Bass–Serre inclusions and stable letter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint

variable {X : Type} [TopologicalSpace X]

private def continuousSideHolonomy {A : Type} [Group A]
    (f : X → A →* PSL2) (hf : ∀ a, Continuous fun x => f x a) : A →* C(X,PSL2) where
  toFun a := ⟨fun x => f x a,hf a⟩
  map_one' := ContinuousMap.ext fun x => map_one (f x)
  map_mul' a b := ContinuousMap.ext fun x => map_mul (f x) a b

private def evalContinuousHolonomy {R : CofiniteSurfaceGroup}
    (f : Deck R.val →* C(X,PSL2)) (x : X) : Representation R :=
  ⟨{toFun := fun b => f b x
    map_one' := congrArg (fun F : C(X,PSL2) => F x) f.map_one
    map_mul' := fun b c => congrArg (fun F : C(X,PSL2) => F x) (f.map_mul b c)}⟩

private theorem continuous_evalContinuousHolonomy {R : CofiniteSurfaceGroup}
    (f : Deck R.val →* C(X,PSL2)) : Continuous (evalContinuousHolonomy f) := by
  exact continuous_induced_rng.mpr (continuous_pi fun b => (f b).continuous)

/-- The original separating presentation glues the continuous family
itself, and evaluation gives the unique original representation at each
parameter with exactly those two side restrictions. -/
theorem continuous_gluing_on_original_separating_cut
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} (D : CutSides a)
    (hPres : SeparatingPresentation.{0} D)
    (f : X → componentStabilizer a D.left →* PSL2)
    (g : X → componentStabilizer a D.right →* PSL2)
    (hf : ∀ b, Continuous fun x => f x b)
    (hg : ∀ b, Continuous fun x => g x b)
    (hEdge : ∀ x (b : wallStabilizer a), f x (edgeToLeft D b) = g x (edgeToRight D b)) :
    ∃ rho : X → Representation R, Continuous rho ∧
      (∀ x (b : componentStabilizer a D.left), (rho x).hom b.val = f x b) ∧
      (∀ x (b : componentStabilizer a D.right), (rho x).hom b.val = g x b) ∧
      ∀ x (tau : Representation R),
        (∀ b : componentStabilizer a D.left, tau.hom b.val = f x b) →
        (∀ b : componentStabilizer a D.right, tau.hom b.val = g x b) → tau.hom = (rho x).hom := by
  classical
  let F := continuousSideHolonomy f hf
  let G := continuousSideHolonomy g hg
  have hCompat (b : wallStabilizer a) : F (edgeToLeft D b) = G (edgeToRight D b) :=
    ContinuousMap.ext fun x => hEdge x b
  obtain ⟨A,hA,_⟩ := hPres.2 C(X,PSL2) F G hCompat
  let rho := evalContinuousHolonomy A
  have hLeft (x : X) (b : componentStabilizer a D.left) : (rho x).hom b.val = f x b :=
    congrArg (fun v : C(X,PSL2) => v x) (hA.1 b)
  have hRight (x : X) (b : componentStabilizer a D.right) : (rho x).hom b.val = g x b :=
    congrArg (fun v : C(X,PSL2) => v x) (hA.2 b)
  refine ⟨rho,continuous_evalContinuousHolonomy A,hLeft,hRight,?_⟩
  intro x tau htL htR
  obtain ⟨q,hq,hUnique⟩ := hPres.2 PSL2 (f x) (g x) (hEdge x)
  exact (hUnique _ ⟨htL,htR⟩).trans (hUnique _ ⟨hLeft x,hRight x⟩).symm

/-- The original nonseparating presentation glues the continuous
actual chamber family by its original stable-letter holonomy. -/
theorem continuous_gluing_on_original_nonseparating_cut
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} {D : CutSides a}
    (S : NonseparatingSides D) (hPres : NonseparatingPresentation.{0} S)
    (f : X → componentStabilizer a D.left →* PSL2) (k : C(X,PSL2))
    (hf : ∀ b, Continuous fun x => f x b)
    (hEdge : ∀ x (b : wallStabilizer a),
      (k x)⁻¹ * f x (edgeToLeft D b) * k x = f x (edgeConjugateLeft S b)) :
    ∃ rho : X → Representation R, Continuous rho ∧
      (∀ x, (rho x).hom S.stableLetter = k x) ∧
      (∀ x (b : componentStabilizer a D.left), (rho x).hom b.val = f x b) ∧
      ∀ x (tau : Representation R), tau.hom S.stableLetter = k x →
        (∀ b : componentStabilizer a D.left, tau.hom b.val = f x b) → tau.hom = (rho x).hom := by
  classical
  let F := continuousSideHolonomy f hf
  have hCompat (b : wallStabilizer a) :
      k⁻¹ * F (edgeToLeft D b) * k = F (edgeConjugateLeft S b) :=
    ContinuousMap.ext fun x => hEdge x b
  obtain ⟨A,hA,_⟩ := hPres C(X,PSL2) F k hCompat
  let rho := evalContinuousHolonomy A
  have hStable (x : X) : (rho x).hom S.stableLetter = k x :=
    congrArg (fun v : C(X,PSL2) => v x) hA.1
  have hLeft (x : X) (b : componentStabilizer a D.left) : (rho x).hom b.val = f x b :=
    congrArg (fun v : C(X,PSL2) => v x) (hA.2 b)
  refine ⟨rho,continuous_evalContinuousHolonomy A,hStable,hLeft,?_⟩
  intro x tau ht htL
  obtain ⟨q,hq,hUnique⟩ := hPres PSL2 (f x) (k x) (hEdge x)
  exact (hUnique _ ⟨ht,htL⟩).trans (hUnique _ ⟨hStable x,hLeft x⟩).symm

#print axioms continuous_gluing_on_original_separating_cut
#print axioms continuous_gluing_on_original_nonseparating_cut

end WP.V5.BoundaryRelabelProposal
