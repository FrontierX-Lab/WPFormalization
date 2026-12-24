import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailGenus

/-! Identify an irreducible old component through a retained marking of a second tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

private theorem into_side {X Y Z : Scheme.{0}} (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsClosedImmersion i] [IsClosedImmersion j] (hc : Set.range i ∪ Set.range j = Set.univ)
    {L : Set Z} (hL : IsPreirreducible L) {p : Z} (hp : p ∈ L) (hn : p ∉ Set.range j) :
    L ⊆ Set.range i := by
  intro x hx
  by_contra he
  obtain ⟨z,_,hi,hj⟩ := hL _ _ i.isClosedEmbedding.isClosed_range.isOpen_compl
    j.isClosedEmbedding.isClosed_range.isOpen_compl ⟨x,hx,he⟩ ⟨p,hp,hn⟩
  exact (hc.ge (Set.mem_univ z)).elim hi hj

variable {F : StableMarkedCurveFamily K g n} {X : StableMarkedCurveFamily K g (n + 1)}
    {A : StableMarkedCurveFamily K 0 3} {t : Fin n}

theorem retained_off (I : Split F t A X) {v : Fin n} (hv : v ≠ t) :
    X.prestable.marks v.succ o ∉ Set.range I.j := by
  rw [I.away v hv]
  rintro ⟨x,hx⟩
  obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback I.meet
    (F.prestable.marks v o) x hx.symm
  exact Set.disjoint_left.mp (F.prestable.disjoint hv) (Set.mem_range_self o) ⟨z,hz⟩

theorem terminal_off (I : Split F t A X) {v : Fin (n + 1)} (hv : v = 0 ∨ v = t.succ) :
    X.prestable.marks v o ∉ Set.range I.i := by
  obtain ⟨w,hw,he⟩ : ∃ w : Fin 3, w ≠ 2 ∧ X.prestable.marks v = A.prestable.marks w ≫ I.j := by
    rcases hv with rfl|rfl
    · exact ⟨0,by decide,I.fresh⟩
    exact ⟨1,by decide,I.here⟩
  rw [he]
  rintro ⟨x,hx⟩
  obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback I.meet x (A.prestable.marks w o) hx
  exact Set.disjoint_left.mp (A.prestable.disjoint hw) (Set.mem_range_self o) ⟨z,hz⟩

theorem terminal_in (I : Split F t A X) {v : Fin (n + 1)} (hv : v = 0 ∨ v = t.succ) :
    X.prestable.marks v o ∈ Set.range I.j :=
  (I.cover.ge (Set.mem_univ _)).resolve_left (terminal_off I hv)

theorem component_image {G : StableMarkedCurveFamily K g n}
    {Y : StableMarkedCurveFamily K g (n + 1)} {D : StableMarkedCurveFamily K 0 3} {u : Fin n}
    [IrreducibleSpace F.prestable.curve] [IrreducibleSpace D.prestable.curve]
    (I : Split F t A X) (J : Split G u D Y) (e : X.prestable.curve ≅ Y.prestable.curve)
    {v : Fin n} (hv : v ≠ t) {r : Fin (n + 1)} (hr : r = 0 ∨ r = u.succ)
    (he : X.prestable.marks v.succ ≫ e.hom = Y.prestable.marks r) :
    Set.range (I.i ≫ e.hom) = Set.range J.j := by
  have h₁ : Set.range (I.i ≫ e.hom) ∪ Set.range (I.j ≫ e.hom) = Set.univ := by
    change Set.range (e.hom ∘ I.i) ∪ Set.range (e.hom ∘ I.j) = Set.univ
    rw [Set.range_comp,Set.range_comp,← Set.image_union,I.cover,Set.image_univ,
      e.hom.surjective.range_eq]
  have h₂ : IsPreirreducible (Set.range (I.i ≫ e.hom)) := by
    rw [← Set.image_univ]
    exact PreirreducibleSpace.isPreirreducible_univ.image _ (I.i ≫ e.hom).continuous.continuousOn
  have h₃ : IsPreirreducible (Set.range J.j) := by
    rw [← Set.image_univ]
    exact PreirreducibleSpace.isPreirreducible_univ.image _ J.j.continuous.continuousOn
  have h₄ : Y.prestable.marks r o ∉ Set.range (I.j ≫ e.hom) := by
    rw [← he]
    rintro ⟨x,hx⟩
    exact retained_off I hv ⟨x,e.hom.homeomorph.injective hx⟩
  have h₅ := (h₁.ge (Set.mem_univ _)).resolve_right h₄
  exact Set.Subset.antisymm
    (into_side J.j J.i ((Set.union_comm _ _).trans J.cover) h₂ h₅ (terminal_off J hr))
    (into_side _ _ h₁ h₃ (terminal_in J hr) h₄)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
