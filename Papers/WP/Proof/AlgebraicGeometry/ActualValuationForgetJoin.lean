import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetRetainedJoin

/-! Inductive removal of the first mark by attaching and removing an elliptic tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {S : Scheme.{0}} {g n : ℕ} {K : Type} [Field K] [IsAlgClosed K] (y : pt K ⟶ S)
    (A : StableMarkedCurveFamily S g (n + 1 + 1)) (E : StableMarkedCurveFamily S 1 1)
    (D : StableMarkedCurveFamily S (g + 1) (n + 1))
    (i : A.prestable.curve ⟶ D.prestable.curve)
    (j : E.prestable.curve ⟶ D.prestable.curve)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ D.prestable.projection = A.prestable.projection)
    (hj : j ≫ D.prestable.projection = E.prestable.projection)
    (hs : IsPullback (A.prestable.marks (Fin.last (n + 1))) (E.prestable.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hm : ∀ t : Fin (n + 1), D.prestable.marks t = A.prestable.marks t.castSucc ≫ i)

variable [IsAffine S] [IsReduced S] [Finite (irreducibleComponents S)]

omit [IsAffine S] in
theorem reduced {d l : ℕ} (B : StableMarkedCurveFamily S d l) : IsReduced B.prestable.curve := by
  let _ := B.prestable.flat
  let _ := B.prestable.reduced
  exact GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents
    B.prestable.projection

set_option maxHeartbeats 1150000 in
-- The new attaching mark is the image of the final surviving mark on the original family.
include hi hj hs hc hm in
theorem step_of_join (s : S ⟶ pt ℂ) (hg : 0 < g) (h : Step y D) : Step y A := by
  obtain ⟨C,c,ho,hu,hm',hf,hd⟩ := h
  let _ := reduced D
  let _ := reduced C
  let _ := E.prestable.proper
  let _ := C.prestable.proper
  let _ : C.prestable.curve.IsSeparated := by
    constructor
    have he : IsSeparated (C.prestable.projection ≫ terminal.from S) := inferInstance
    rwa [terminal.comp_from] at he
  let a := A.prestable.marks (Fin.last (n + 1))
  have hdis : Disjoint (Set.range (A.prestable.marks 0)) (Set.range a) :=
    A.prestable.disjoint (show (0 : Fin (n + 1 + 1)) ≠ Fin.last (n + 1) by
      intro e
      have hval := congrArg Fin.val e
      simp at hval)
  have hdesc : Descends D.prestable.projection (A.prestable.marks 0 ≫ i) c := by
    rw [hm 0] at hd
    exact hd
  obtain ⟨f,hf₁,hf₂⟩ := retraction hi (A.prestable.section_eq _) hs hc hdis hdesc
  obtain ⟨U,v,l,_,_,_,hv,hs',hc',_⟩ :=
    side (E.prestable.section_eq 0) hs hc f hf₁ hf₂
  let p := l ≫ C.prestable.projection
  have hp : v ≫ p = A.prestable.projection := by
    unfold p
    rw [← Category.assoc,hv,Category.assoc,ho,hi]
  have ha : (a ≫ v) ≫ p = 𝟙 _ := by rw [Category.assoc,hp,A.prestable.section_eq]
  have hj' : (j ≫ c) ≫ C.prestable.projection = E.prestable.projection := by
    rw [Category.assoc,ho,hj]
  let b := fun t : Fin n => A.prestable.marks t.castSucc.succ ≫ v
  have hb : ∀ t, b t ≫ l = C.prestable.marks t := by
    intro t
    unfold b
    rw [Category.assoc,hv,← hm',hm,Category.assoc]
    rfl
  let F := Detach.stable s E C hg ha (show l ≫ C.prestable.projection = p from rfl)
    hj' hs' hc' b hb
  refine ⟨F,v,hp,inferInstance,?_,?_, restricted_descent hi (E.prestable.section_eq 0)
    hs hc hdis hv hdesc⟩
  · let w : Fin (n + 1) → (S ⟶ U) := Fin.snoc b (a ≫ v)
    intro t
    change A.prestable.marks t.succ ≫ v = w t
    cases t using Fin.lastCases
    · unfold w
      rw [Fin.snoc_last]
      rfl
    unfold w
    rw [Fin.snoc_castSucc]
  intro hret
  let _ : IsReduced (pullback p y) :=
    actualPointedPrestableGeometricFibre_isReduced F.prestable y
  exact restricted_iso y hi ho (show l ≫ C.prestable.projection = p from rfl)
    hp hv (hf (retained_join y A E D i j hi hj hs hc hm hret))

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
