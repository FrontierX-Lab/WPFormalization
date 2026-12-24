import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftRoot

/-! Flatten successive chamber inclusions into simultaneous tests on original parent words. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

inductive Nested : (Y : Fixed) → List Y.Words → Prop
  | nil (Y : Fixed) : Nested Y []
  | cons {Y : Fixed} {i j : Fin Y.n} {v : Y.Words}
      (hv : Ends Y i j v) (hi : Y.L i = 0) (hj : Y.L j = 0)
      (C : NeckCut Y 1 v) (E : Enumeration C.extend.D 1)
      (he : E.index E.root = C.extend.D.cuspVertex i) (M : Placement C E)
      (a : Y.G) {z : List (retained C E).Words} (hz : Nested (retained C E) z) :
      Nested Y ((a • v) :: z.map (fun t => a • link C E M t))

def fits {α : Type} (d : α → ℝ) (z : List α) (q : List ℝ) :=
  List.Forall₂ (fun w r => d w ∈ Ioo 0 r) z q

theorem fits_map {α β : Type} (f : α → β) (d : β → ℝ)
    (z : List α) (q : List ℝ) :
    fits d (z.map f) q ↔ fits (fun a => d (f a)) z q := by
  unfold fits
  induction z generalizing q with
  | nil => cases q <;> simp
  | cons w z ih =>
    cases q with
    | nil => simp
    | cons r q => rw [List.map_cons,List.forall₂_cons,List.forall₂_cons,ih]

theorem flatten {S : Fixed} {q : List ℝ} {B : Tests S} (h : DisjointEvent S q B) :
    ∃ W : Set (List S.Words), (∀ z ∈ W, Nested S z) ∧
      ∀ d, d ∈ B ↔ ∃ z ∈ W, fits d z q := by
  induction h with
  | nil Y =>
    exact ⟨{[]},by rintro z rfl; exact .nil _,fun _ =>
      ⟨fun _ => ⟨[],rfl,.nil⟩,fun _ => mem_univ _⟩⟩
  | @cons Y i j v r q hv hi hj _ _ C E he M D _ ih =>
    obtain ⟨W,hw,ht⟩ := ih
    let f (a : Y.G) (t) := a • link C E M t
    let U : Set (List Y.Words) :=
      {l | ∃ (a : Y.G) (z : List (retained C E).Words), z ∈ W ∧ l = (a • v)::z.map (f a)}
    refine ⟨U,?_,?_⟩
    · rintro l ⟨a,z,hz,rfl⟩
      exact .cons hv hi hj C E he M a (hw z hz)
    intro d
    constructor
    · rintro ⟨a,ha,hb⟩
      obtain ⟨z,hz,hc⟩ := (ht _).mp hb
      exact ⟨_,⟨a,z,hz,rfl⟩,.cons ha ((fits_map (f a) d z q).mpr hc)⟩
    rintro ⟨l,⟨a,z,hz,rfl⟩,hl⟩
    obtain ⟨ha,hb⟩ := List.forall₂_cons.mp hl
    exact ⟨a,ha,(ht _).mpr ⟨z,hz,(fits_map (f a) d z q).mp hb⟩⟩

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
