import Papers.WP.Proof.Local.DisjointCarriers.GraphSeamWords
import Mathlib.Topology.Algebra.ConstMulAction

/-! A returned closed-core point has either no seam crossing or exactly
one. The two-closed-halfplane separation of genuine cuffs rules out all
longer words, including words passing around a nonseparating cycle. -/

set_option autoImplicit false
open Set

namespace WP.V5.Stage1.DisjointCarriers.GraphSeam

variable {V E G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {A : Algebra V E G} (P : Geometry A X)

/-- The strengthened disjointness holds for the literal closed
hyperbolic halfplanes. The closed core is the closure of its interior. -/
structure ClosedHalfplaneSeparation : Prop where
  core_exterior : ∀ e, Disjoint (closure (P.interior (A.origin e))) (P.exterior e)
  precise : ∀ (e f : E), A.origin e = A.origin f → ∀ (g : A.group (A.origin e)),
    (e ≠ f ∨ g.val ∉ A.cuff e) →
    Disjoint ((fun x : X => g.val • x) '' closure (P.exterior e)) (closure (P.exterior f))

namespace Word

theorem closed_core_preserved (a : V) (g : A.group a)
    {x : X} (hx : x ∈ closure (P.interior a)) :
    g.val • x ∈ closure (P.interior a) := by
  apply closure_mono _ (mem_closure_image (continuous_const_smul g.val).continuousAt hx)
  rintro _ ⟨y,hy,rfl⟩
  exact P.preserves a g y hy

private theorem shortest_action_mem_zone_closure {a b : V} (w : Word A a b) (hw : w.Shortest)
    {x : X} (hx : x ∈ closure (P.interior b)) : w.eval • x ∈ closure (w.zone P) := by
  apply closure_mono _ (mem_closure_image (continuous_const_smul w.eval).continuousAt hx)
  rintro _ ⟨y,hy,rfl⟩
  exact shortest_action_mem_zone P w hw hy

private theorem closed_zone_avoids_backtrack (S : ClosedHalfplaneSeparation P)
    (e : E) (g : A.group (A.origin e)) {a b : V}
    (w : Word A a b) (h : a = A.origin (A.reverse e))
    (hMin : (Word.step e g (h ▸ w)).Shortest) (hNonempty : 0 < w.crossings) :
    Disjoint (closure (w.zone P)) (closure (P.exterior (A.reverse e))) := by
  cases w with
  | here v hval => simp at hNonempty
  | @step v f hval tail =>
    let M : X ≃ₜ X := Homeomorph.smul hval.val
    change Disjoint (closure (M '' P.exterior f)) (closure (P.exterior (A.reverse e)))
    rw [← M.image_closure]
    apply S.precise f (A.reverse e) h hval
    by_cases hf : f = A.reverse e
    · subst f
      have hProof : h = rfl := Subsingleton.elim _ _
      rw [hProof] at hMin
      exact Or.inr (shortest_no_backtrack e g hval tail hMin)
    · exact Or.inl hf

private theorem closed_core_disjoint_exterior_image (S : ClosedHalfplaneSeparation P)
    (e : E) (g : A.group (A.origin e)) :
    Disjoint ((fun x : X => g.val • x) '' P.exterior e) (closure (P.interior (A.origin e))) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ hClosed
  have hBack := closed_core_preserved P (A.origin e) g⁻¹ hClosed
  have hyClosed : y ∈ closure (P.interior (A.origin e)) := by
    simpa only [Subgroup.coe_inv,inv_smul_smul] using hBack
  exact Set.disjoint_left.mp (S.core_exterior e) hyClosed hy

/-- Two or more crossings in a shortest route place every point of the
source closed core strictly outside the final closed core. -/
theorem crossings_le_one_of_closed_return (S : ClosedHalfplaneSeparation P)
    {a b : V} (w : Word A a b) (hw : w.Shortest)
    {x : X} (hx : x ∈ closure (P.interior b))
    (hy : w.eval • x ∈ closure (P.interior a)) : w.crossings ≤ 1 := by
  cases w with
  | here _ _ => simp
  | step e g w =>
    by_contra! hLen
    have hNonempty : 0 < w.crossings := by simp only [crossings] at hLen; omega
    have hNear := shortest_action_mem_zone_closure P w (shortest_tail e g w hw) hx
    have hDisj := closed_zone_avoids_backtrack P S e g w rfl hw hNonempty
    have hSide := fun h => Set.disjoint_left.mp hDisj hNear h
    have hCross := P.crossing e (w.eval • x) hSide
    have hImage : (Word.step e g w).eval • x ∈ (fun y : X => g.val • y) '' P.exterior e :=
      ⟨A.transition e • (w.eval • x),hCross,by simp only [eval,mul_smul]⟩
    exact Set.disjoint_left.mp (closed_core_disjoint_exterior_image P S e g) hImage hy

private theorem eval_mem_piece_of_zero_crossings {a b : V} (w : Word A a b) (h : w.crossings = 0) :
    a = b ∧ w.eval ∈ A.group a := by
  cases w with
  | here v g => exact ⟨rfl,g.property⟩
  | step e g tail => simp at h

/-- A word with at most one crossing is either a vertex element or the
literal chosen transition preceded and followed by vertex elements. -/
theorem zero_or_one_crossing {a b : V} (w : Word A a b) (h : w.crossings ≤ 1) :
    (a = b ∧ w.eval ∈ A.group a) ∨
    ∃ (e : E), A.origin e = a ∧ A.origin (A.reverse e) = b ∧
      ∃ (g : A.group a) (k : A.group b), w.eval = g.val * A.transition e * k.val := by
  cases w with
  | here v g => exact Or.inl ⟨rfl,g.property⟩
  | step e g w =>
    have hZero : w.crossings = 0 := by simp only [crossings] at h; omega
    obtain ⟨he,hk⟩ := eval_mem_piece_of_zero_crossings w hZero
    refine Or.inr ⟨e,rfl,he,g,⟨w.eval,he ▸ hk⟩,rfl⟩

end Word

/-- Every actual ambient identification between closed cores has a
witness using at most one original named seam. -/
theorem exists_short_route_of_closed_return (S : ClosedHalfplaneSeparation P)
    (hConnect : ∀ a b : V, ∃ w : Word A a b, w.eval = 1)
    {a b : V} {g : G} (hg : g ∈ generated A)
    {x : X} (hx : x ∈ closure (P.interior b)) (hy : g • x ∈ closure (P.interior a)) :
    ∃ w : Word A a b, w.eval = g ∧ w.crossings ≤ 1 := by
  obtain ⟨p,hp⟩ := exists_route_of_mem_generated A hConnect a b hg
  obtain ⟨w,hw,he⟩ := Word.exists_shortest p
  have hEval := he.trans hp
  exact ⟨w,hEval,Word.crossings_le_one_of_closed_return P S w hw hx (hEval.symm ▸ hy)⟩

end WP.V5.Stage1.DisjointCarriers.GraphSeam
