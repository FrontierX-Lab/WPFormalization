import Papers.WP.Proof.AlgebraicGeometry.ActualRationalChainSpecialPoints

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

variable [Finite (IrreducibleComponent X)] [ConnectedSpace ↥X]
    (s : Fin 5 → (Spec (CommRingCat.of K) ⟶ X))

/-- An endpoint carries two distinct marked points. Its third special point is
either the central mark or an attaching point to the central component. -/
theorem endpoint_triple (A B M : C) (hc : ∀ Z : C, Z = A ∨ Z = B ∨ Z = M)
    (hd : A ≠ M → B ≠ M → Disjoint A.val B.val)
    (x y z : X) (hx : x ∈ markedSet s) (hy : y ∈ markedSet s) (hz : z ∈ markedSet s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : ∀ Z : C, x ∈ Z.val ↔ Z = A) (hb : ∀ Z : C, y ∈ Z.val ↔ Z = A)
    (hm : z ∈ M.val) : Triple s A := by
  refine ⟨x, ⟨(ha A).mpr rfl, .inl hx⟩, y, ⟨(hb A).mpr rfl, .inl hy⟩, ?_⟩
  by_cases h : A = M
  · exact ⟨z, ⟨h.symm ▸ hm, .inl hz⟩, hxy, hxz, hyz⟩
  obtain ⟨r, hr, hr'⟩ := endpoint_meets A B M hc hd h
  exact ⟨r, ⟨hr, .inr ⟨_, M.property, fun e => Ne.symm h (Subtype.ext e), hr'⟩⟩, hxy,
    fun e => Ne.symm h ((ha M).mp (e.symm ▸ hr')), fun e => Ne.symm h ((hb M).mp (e.symm ▸ hr'))⟩

theorem chain_triples (A B M : C) (hc : ∀ Z : C, Z = A ∨ Z = B ∨ Z = M)
    (hd : A ≠ M → B ≠ M → Disjoint A.val B.val)
    (z : Spec (CommRingCat.of K)) (hs : Function.Injective (fun i => s i z))
    (ha : ∀ Z : C, s 0 z ∈ Z.val ↔ Z = A) (ha' : ∀ Z : C, s 1 z ∈ Z.val ↔ Z = A)
    (hm : ∀ Z : C, s 2 z ∈ Z.val ↔ Z = M)
    (hb : ∀ Z : C, s 3 z ∈ Z.val ↔ Z = B) (hb' : ∀ Z : C, s 4 z ∈ Z.val ↔ Z = B) :
    ∀ Z : C, Triple s Z := by
  have hmark (i : Fin 5) : s i z ∈ markedSet s := ⟨i, z, rfl⟩
  have hA := endpoint_triple s A B M hc hd _ _ _ (hmark 0) (hmark 1) (hmark 2)
    (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide)) ha ha' ((hm M).mpr rfl)
  have hc' : ∀ Z : C, Z = B ∨ Z = A ∨ Z = M := fun Z => or_left_comm.mp (hc Z)
  have hd' : B ≠ M → A ≠ M → Disjoint B.val A.val := fun f g => (hd g f).symm
  have hB := endpoint_triple s B A M hc' hd' _ _ _ (hmark 3) (hmark 4) (hmark 2)
    (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide)) hb hb' ((hm M).mpr rfl)
  intro Z
  rcases hc Z with h | h | h
  · exact h.symm ▸ hA
  · exact h.symm ▸ hB
  subst Z
  by_cases f : A = M
  · exact f ▸ hA
  by_cases g : B = M
  · exact g ▸ hB
  obtain ⟨x, hx, hx'⟩ := endpoint_meets A B M hc hd f
  obtain ⟨y, hy, hy'⟩ := endpoint_meets B A M hc' hd' g
  exact ⟨x, ⟨hx', .inr ⟨_, A.property, fun e => f (Subtype.ext e), hx⟩⟩,
    y, ⟨hy', .inr ⟨_, B.property, fun e => g (Subtype.ext e), hy⟩⟩,
    s 2 z, ⟨(hm M).mpr rfl, .inl (hmark 2)⟩,
    fun e => Set.disjoint_left.mp (hd f g) hx (e.symm ▸ hy),
    fun e => f ((hm A).mp (e ▸ hx)), fun e => g ((hm B).mp (e ▸ hy))⟩

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction
