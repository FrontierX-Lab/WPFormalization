import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAuxiliaryDisjoint

/-! Actual split comparison divisors on the target of any marked isomorphism.
Their cardinalities are independent of all equations and normalizations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)

open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {F} {G : StableMarkedCurveFamily (pt K) g n}
    {l r s : ℕ} {x : Triple F} {y : Triple G} (p : Data x k l)

include p in
theorem counts (q : Data y r s) (a : F ≅ G) : k = r ∧ l = s := by
  have h₁ := p.c5.frame.length_eq q.c5.frame a
  have h₂ := p.q5.frame.length_eq q.q5.frame a
  have h₃ := x.two.length_eq y.two a
  have h₄ := x.three.length_eq y.three a
  omega

variable [IsAlgClosed K] [CharZero K] (q : Data y k l)

theorem common_auxiliary (a : F ≅ G) (hr : 2 < 2 * g + n)
    (hc : Good p.cubic) (hd : Good p.quad) (he : Good q.cubic) (hf : Good q.quad)
    (S : Set G.prestable.curve) (hS : S.Finite) :
    ∃ (L : Divisor G 3) (M : Divisor G 2) (t : Data y L.count M.count),
      t.cubic = L.toCut ∧ t.quad = M.toCut ∧ Good t.cubic ∧ Good t.quad ∧
      Apart t.cubic t.quad ∧ Disjoint S (Set.range L.f ∪ Set.range M.f) ∧
      (p.move a y hc hd).Allowed t.cubic t.quad ∧ q.Allowed t.cubic t.quad := by
  obtain ⟨V,hV,hv⟩ := avoid_data hr (p.move a y hc hd) (hc.move a) (hd.move a)
  obtain ⟨W,hW,hw⟩ := avoid_data hr q he hf
  obtain ⟨L,M,t,ht,ht',h₁,h₂,h₃,h₄⟩ :=
    split_symbol G hr y (S ∪ V ∪ W) ((hS.union hV).union hW)
  obtain ⟨hsv,hMw⟩ := Set.disjoint_union_left.mp h₄
  obtain ⟨hs,hMv⟩ := Set.disjoint_union_left.mp hsv
  refine ⟨L,M,t,ht,ht',h₁,h₂,h₃,hs,?_⟩
  rw [ht,ht']
  exact ⟨hv L M hMv,hw L M hMw⟩

theorem comparison (a : F ≅ G) (hr : 2 < 2 * g + n)
    (hc : Good p.cubic) (hd : Good p.quad) (he : Good q.cubic) (hf : Good q.quad) :
    ∃ h : Symbol.Comparison p q a, ∃ t : Data y h.u h.v,
      t.cubic = h.D ∧ t.quad = h.E ∧ Apart t.cubic t.quad := by
  obtain ⟨L,M,t,_,_,h₁,h₂,h₃,_,h₄,h₅⟩ :=
    common_auxiliary p q a hr hc hd he hf ∅ Set.finite_empty
  exact ⟨⟨L.count,M.count,t.cubic,t.quad,h₁,h₂,hc,hd,h₄,h₅⟩,t,rfl,rfl,h₃⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
