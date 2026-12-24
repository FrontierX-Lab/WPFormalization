import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRead

/-! Cocycles on a common refinement and their restriction under a scheme map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u

variable {K L : Type u} [CommRing K] [CommRing L] {X Y : Scheme.{u}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of L)} {g : Y ⟶ X}
    {n m : ℕ} (U : Fin n → X.Opens) (V : Fin m → X.Opens)

theorem common [IsAffineHom (pullback.diagonal (terminal.from X))]
    (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤)
    (c : ∀ i, IsAffineOpen (V i)) (d : iSup V = ⊤) :
    ∃ (k : ℕ) (W : Fin k → X.Opens) (l : Fin k → Fin n) (r : Fin k → Fin m),
      (∀ i, IsAffineOpen (W i)) ∧ iSup W = ⊤ ∧
        (∀ i, W i ≤ U (l i)) ∧ (∀ i, W i ≤ V (r i)) := by
  let e := (Fintype.equivFin (Fin n × Fin m)).symm
  let W (i : Fin n × Fin m) := U i.1 ⊓ V i.2
  refine ⟨_, W ∘ e, fun i => (e i).1, fun i => (e i).2,
    fun i => (a _).inf (c _), ?_, fun _ => inf_le_left, fun _ => inf_le_right⟩
  refine (e.surjective.iSup_comp W).trans ?_
  rw [iSup_prod]
  simp only [W, ← inf_iSup_eq, d, inf_top_eq, b]

theorem read_surjective (q : X ⟶ Spec (CommRingCat.of K))
    (a : ∀ i, IsAffineOpen (U i)) (b : iSup U = ⊤) :
    Function.Surjective (readClass q U a b) := by
  intro x
  obtain ⟨y,rfl⟩ := (finiteAffineOpensCechEquivNativeH1 q U a b).surjective x
  induction y using Submodule.Quotient.induction_on with
  | _ s => exact ⟨s,rfl⟩

def SectionPull (g : Y ⟶ X) (s : Cocycles q U)
    (t : Cocycles p (affinePulledCover (g := g) U)) : Prop :=
  ∀ i j, t.val i j = g.app (U i ⊓ U j) (s.val i j)

theorem pull_restrict (r : Fin m → Fin n) (h : ∀ i, V i ≤ U (r i))
    (s : Cocycles q U) (t : Cocycles p (affinePulledCover (g := g) U))
    (ht : SectionPull U g s t) :
    SectionPull V g (restrictLinear q U V r h s)
      (restrictLinear p _ (affinePulledCover (g := g) V) r
        (fun i => (Opens.map g.base).monotone (h i)) t) := by
  intro i j
  let m := (homOfLE (inf_le_inf (h i) (h j))).op
  change Y.presheaf.map ((Opens.map g.base).map m.unop).op (t.val (r i) (r j)) =
    g.app (V i ⊓ V j) (X.presheaf.map m (s.val (r i) (r j)))
  rw [ht]
  exact congrArg (fun f => f (s.val (r i) (r j))) (g.naturality m).symm

theorem pull_unique {s : Cocycles q U} {t t' : Cocycles p (affinePulledCover (g := g) U)}
    (ht : SectionPull U g s t) (ht' : SectionPull U g s t') : t = t' := by
  apply Subtype.ext
  funext i j
  exact (ht i j).trans (ht' i j).symm

end WP.AlgebraicGeometry.MarkedCurves.Hodge
