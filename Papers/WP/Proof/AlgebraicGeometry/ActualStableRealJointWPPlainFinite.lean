import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainShape

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

variable {C D Z : Physical.Object g n} {m k : ℕ}
attribute [local instance] PlainPiece.smooth
namespace PlainSplit
variable (R : PlainSplit Z k) (A : PlainSplit C m) (B : PlainSplit D m)

theorem representatives :
    ∃ S : Set (Physical.Object g n), S.Finite ∧
      ∀ D, (∃ a, A.Presents D a) → ∃ Y ∈ S, Nonempty (D ⟶ Y) := by
  let P := {p : A.Pattern // ∃ D a, A.Presents D a ∧ A.pattern D a = p}
  let _ := A.finite_patterns
  let _ : Finite P := inferInstanceAs (Finite {p : A.Pattern //
    ∃ D a, A.Presents D a ∧ A.pattern D a = p})
  choose Y a ha hY using fun p : P => p.property
  refine ⟨Set.range Y,Set.finite_range Y,?_⟩
  rintro D ⟨b,hb⟩
  let p : P := ⟨_,D,b,hb,rfl⟩
  exact ⟨Y p,Set.mem_range_self p,A.recover hb (ha p) (hY p).symm⟩

def takes (p : Shape k m) (C : Physical.Object g n) : Prop :=
  ∃ (A : PlainSplit C m) (e : Plain Z ≃ Plain C),
    MapsPlots e ∧ MapsPlots e.symm ∧ R.shape A e = p ∧ A.Presents C A.original

theorem fixed_shape (p : Shape k m) :
    ∃ S : Set (Physical.Object g n), S.Finite ∧
      ∀ D, R.takes p D → ∃ Y ∈ S, Nonempty (D ⟶ Y) := by
  by_cases h : ∃ C, R.takes p C
  · obtain ⟨C,A,e,he,he',hp,_⟩ := h
    obtain ⟨S,hS,h⟩ := A.representatives
    refine ⟨S,hS,?_⟩
    rintro D ⟨B,f,hf,hf',hq,hB⟩
    exact h D (R.same_shape A B he he' hf hf' (hp.trans hq.symm) hB)
  exact ⟨∅,Set.finite_empty,fun D hd => (h ⟨D,hd⟩).elim⟩

end PlainSplit

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
