import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCutLiftMarks

/-! Separating a stable rational tree along its attaching points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine RationalTree TopologicalSpace
open Scheme.IdealSheafData

def LineCase (P : Goal K) : Prop :=
  ∀ {n : ℕ} (s : Fin n → (k ⟶ projectiveLine K)), 3 ≤ n →
    (∀ i, s i ≫ lineStructureMorphism K = 𝟙 _) →
    Pairwise (fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) →
    P n _ (lineStructureMorphism K) s

/-- The extension problem restricted to a connected closed subtree,
allowing the attaching points to serve as new labels. -/
def OnSubtree (P : Goal K) (q : X ⟶ k) (A : Set (IrreducibleComponent X)) : Prop :=
  ∀ {n : ℕ} {Y : Scheme.{0}} [IsReduced Y] (p : Y ⟶ X) [IsClosedImmersion p],
    Set.range p = locus A → ∀ (s : Fin n → (k ⟶ Y)), (∀ i, s i ≫ p ≫ q = 𝟙 _) →
      Decorated A (values p s) → P n Y (p ≫ q) s

variable {A : Set (IrreducibleComponent X)} {D E : IrreducibleComponent X}
    {q : X ⟶ Spec (CommRingCat.of K)} {V : Type} [CommRing V] [Algebra V K]
    [IsAlgClosed K] [IsReduced X]

theorem single (h : PrestableFieldFibre q 0) (hl : LineCase (Extends V K))
    (D : IrreducibleComponent X) :
    OnSubtree (Extends V K) q {D} := by
  intro n Y _ p _ hp s hs hz
  let : IsReduced (projectiveLine K) := WP.Geometry.ProjectiveLineGeometry.projectiveLine_reduced K
  obtain ⟨i,hi,hg,hr⟩ := actualGenusZero_closedComponent_exists_line q h D.val D.property
  have he : Set.range p = Set.range i := by
    rw [hp,hr]
    ext x
    simp [locus]
  obtain ⟨e,he⟩ := reducedClosedImmersion_exists_iso_of_range_eq p i he
  have h₀ : e.hom ≫ lineStructureMorphism K = p ≫ q := by
    rw [← hg, ← Category.assoc, he]
  let a (j : Fin n) := s j ≫ e.hom
  have ha (j : Fin n) : a j ≫ lineStructureMorphism K = 𝟙 _ := by
    rw [show a j = s j ≫ e.hom from rfl, Category.assoc, h₀, hs]
  have h₁ : values i a = values p s := by
    funext j
    exact congrArg (fun f => f (s j (groundPoint K))) he
  have h₂ := hl a (hz.single rfl) ha (disjoint_values (p := i) (by rw [h₁]; exact hz.injective))
  exact Extends.iso h₂ e h₀ (fun _ => rfl)

set_option maxHeartbeats 1450000 in
-- The chosen cut supplies both actual curves, and both blocks meet the same section.
/-- Glue the extensions of a leaf and the remaining subtree and restore
the original ordering of the labels. -/
theorem add_leaf [IsNoetherian X] (h : PrestableFieldFibre q 0)
    (hl : LineCase (Extends V K)) (hg : Glue (Extends V K)) {x y : X}
    (hd : Tip A D x) (he : Tip A E y) (hne : E ≠ D)
    (ih : OnSubtree (Extends V K) q (remove A D)) :
    OnSubtree (Extends V K) q A := by
  intro n Y _ p _ hp s hs hz
  have : IsProper q := h.proper
  obtain ⟨m,l,e,hm,hl',ha,hb,ht,hr⟩ := split_marks hz (no_triple h.nodal) hd he hne
  obtain ⟨F⟩ := cut_exists h hp hd
  obtain ⟨a,ha₀,ha₁,ha₂,ha₃⟩ := lift_block hs F.i F.u F.section_eq F.image (first e)
    (fun j => F.left_range.symm.le (ha j))
  have heq : F.v ≫ F.j = F.u ≫ F.i := F.pushout.w.symm
  have hv : (F.v ≫ F.j) ≫ p ≫ q = 𝟙 _ := by rw [heq,F.section_eq]
  have hv' : (F.v ≫ F.j ≫ p) (groundPoint K) = x := by
    rw [← Category.assoc,heq,Category.assoc,F.image]
  have hbj (j : Fin l) : values p s (second e j) ∈ Set.range (F.j ≫ p) := by
    rw [F.right_range]
    obtain ⟨W,⟨hW,hz'⟩,_⟩ := hz.unique (second e j)
    exact ⟨W,⟨hW,fun he => hb j (he ▸ hz')⟩,hz'⟩
  obtain ⟨b,hb₀,hb₁,hb₂,hb₃⟩ := lift_block hs F.j F.v hv hv' (second e) hbj
  have hA := hl a (by omega) (fun t => by rw [← F.ground, ← Category.assoc F.i]; exact ha₁ t)
    (disjoint_values (p := F.i ≫ p) (by rw [ha₃]; exact ht))
  have hB := ih (F.j ≫ p) F.right_range b hb₁ (by rw [hb₃]; exact hr)
  have hpush : IsPushout (a (Fin.last m)) (b (Fin.last l)) F.i F.j := by
    rw [ha₀,hb₀]
    exact F.pushout
  have hZ := hg F.i F.j hm hl' F.ground (Category.assoc _ _ _).symm hpush hA hB
  have hvv : Fin.addCases (fun t => a t.castSucc ≫ F.i) (fun t => b t.castSucc ≫ F.j) =
      s ∘ e := by
    funext j
    cases j using Fin.addCases with
    | left j => rw [Fin.addCases_left,ha₂]; rfl
    | right j => rw [Fin.addCases_right,hb₂]; rfl
  rw [hvv] at hZ
  exact Extends.reorder s e hZ

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
