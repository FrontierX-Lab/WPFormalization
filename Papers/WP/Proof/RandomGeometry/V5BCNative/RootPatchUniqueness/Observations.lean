import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.AnglesAtVertices
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Pack

/-! Exact finite-tree reconstruction from all original cubic angle addresses.
Leaf stubs carry no angle, and no geometry decoder is a parameter. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPatchUniqueness
open Common VertexRoot CyclicReroot ComponentPruning
open WP.V5.Brownian.BC.Geometry

def cubicObservation (t : AngleTree) (a : List Bool) : Option (ℝ×ℝ) :=
  (treeAfter t a).bind treeRootAngles

theorem treeAfter_fold_none (a : List Bool) :
    a.foldl (fun state b => state.bind (treeChild b)) (none : Option AngleTree)=none := by
  induction a with
  | nil => rfl
  | cons b a ih => exact ih

theorem cubicObservation_nil (a : List Bool) : cubicObservation .nil a=none := by
  cases a with
  | nil => rfl
  | cons b a => simp only [cubicObservation,treeAfter,List.foldl_cons,Option.bind_some,
      treeChild,treeAfter_fold_none,Option.bind_none]

theorem cubicObservation_false (ab : ℝ×ℝ) (l r : AngleTree) (a : List Bool) :
    cubicObservation (.node ab l r) (false::a)=cubicObservation l a := rfl

theorem cubicObservation_true (ab : ℝ×ℝ) (l r : AngleTree) (a : List Bool) :
    cubicObservation (.node ab l r) (true::a)=cubicObservation r a := rfl

/-- Every branch angle at its original Boolean address determines the whole
finite decorated tree, including nil branches and all continuous angles. -/
theorem cubicObservation_ext (t u : AngleTree)
    (h : ∀ a,cubicObservation t a=cubicObservation u a) : t=u := by
  induction t generalizing u with
  | nil =>
    cases u with
    | nil => rfl
    | node ab l r => have hb := h [];cases hb
  | node ab l r hl hr =>
    cases u with
    | nil => have hb := h [];cases hb
    | node cd m n =>
      have hab : ab=cd := Option.some.inj (h [])
      subst cd
      exact congrArg₂ (BinaryTree.node ab)
        (hl m (fun a => h (false::a))) (hr n (fun a => h (true::a)))

/-- All positive observations are exactly the original cubic indices. -/
theorem cubicObservation_decode_iff (s : Shape) (x : Coordinates s) (a : List Bool) (ab : ℝ×ℝ) :
    cubicObservation (decode s x) a=some ab ↔
      ∃ i : CubicIndex s,nodeAddress s (embedCubicNode s i)=a ∧ cubicAngles s x i=ab := by
  induction s generalizing a with
  | nil =>
    constructor
    · intro h
      change cubicObservation .nil a=some ab at h
      rw [cubicObservation_nil] at h
      cases h
    · rintro ⟨i,_⟩
      exact Empty.elim i
  | node v l r hl hr =>
    cases v
    cases a with
    | nil =>
      constructor
      · intro h
        exact ⟨Sum.inl (),rfl,Option.some.inj h⟩
      · rintro ⟨i,hi,hA⟩
        rcases i with i | (i | i)
        · exact congrArg some hA
        · cases hi
        · cases hi
    | cons b a =>
      cases b
      · constructor
        · intro h
          obtain ⟨i,ha,hA⟩ := (hl (leftCoordinates l r x) a).mp h
          exact ⟨Sum.inr (Sum.inl i),congrArg (false::·) ha,hA⟩
        · rintro ⟨i,hi,hA⟩
          rcases i with i | (i | i)
          · cases hi
          · exact (hl (leftCoordinates l r x) a).mpr ⟨i,List.cons.inj hi |>.2,hA⟩
          · cases hi
      · constructor
        · intro h
          obtain ⟨i,ha,hA⟩ := (hr (rightCoordinates l r x) a).mp h
          exact ⟨Sum.inr (Sum.inr i),congrArg (true::·) ha,hA⟩
        · rintro ⟨i,hi,hA⟩
          rcases i with i | (i | i)
          · cases hi
          · cases hi
          · exact (hr (rightCoordinates l r x) a).mpr ⟨i,List.cons.inj hi |>.2,hA⟩

/-- The original sigma coordinates are recovered, not just the unlabelled shape. -/
theorem finiteTree_of_cubicObservations (t u : FiniteTree)
    (h : ∀ a,cubicObservation (decode t.1 t.2) a=cubicObservation (decode u.1 u.2) a) : t=u := by
  calc
    t=packAngleTree (decode t.1 t.2) := (pack_decode t.1 t.2).symm
    _=packAngleTree (decode u.1 u.2) := congrArg packAngleTree (cubicObservation_ext _ _ h)
    _=u := pack_decode u.1 u.2

end WP.V5.Brownian.BC.RootPatchUniqueness
