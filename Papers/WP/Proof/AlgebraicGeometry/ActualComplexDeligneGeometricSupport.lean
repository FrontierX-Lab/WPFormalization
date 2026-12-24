import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricAligned

/-! The geometric centres used by the comparison are finite and independent
of the choice of point lift of each evaluation map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace Evaluation

open Deligne.Split Deligne.Split.Vanishing ArbitraryLogarithmic

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {g n k l d u v : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {a : F ≅ G} {c w : ℂ} {P : Resolved x k l c} {Q : Resolved y k l w}

variable {D : Cut F d u}
local notation "X" => F.prestable.curve

def support (D : Cut F d u) : Set (Point X) :=
  {z | ∃ i, ∃ A : Place D i, A.point = z}

theorem Geometric.finite (h : Geometric D) (hd : 0 < d) : (support D).Finite := by
  obtain ⟨B,hB⟩ := h
  let _ := B.finite
  let _ := B.closed
  let _ := B.lft
  let _ := B.reduced
  refine (Set.finite_range (Split.point F.prestable.projection B.f)).subset ?_
  rintro _ ⟨i,A,rfl⟩
  obtain ⟨y,hy⟩ := A.lies B hd hB
  exact ⟨y,hy.symm⟩

theorem support_eq (L : ∀ i, Place D i) (x : Triple F) (hr : 2 < 2 * g + n)
    (h : Good D) (hd : 0 < d) (hg : Geometric D) :
    support D = Set.range (fun i => (L i).point) := by
  obtain ⟨B,hB⟩ := hg
  obtain ⟨e,he⟩ := labels B L x hr h hd hB
  apply Set.Subset.antisymm
  · rintro _ ⟨i,A,rfl⟩
    obtain ⟨z,hz⟩ := A.lies B hd hB
    obtain ⟨j,rfl⟩ := e.surjective z
    exact ⟨j,(he j).trans hz.symm⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨i,L i,rfl⟩

theorem support_disjoint {e : ℕ} {E : Cut F e v} (hr : 2 < 2 * g + n)
    (he : 2 ≤ e) (ha : Apart D E) : Disjoint (support D) (support E) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,A,rfl⟩ ⟨j,B,hB⟩
  obtain ⟨m,hm⟩ := A.has_frame
  have hn := A.eval_ne hm hr he ha
  have hm' : ⊤ ≤ B.point ⁻¹ᵁ Split.W (Split.opens F) m := hB.symm ▸ hm
  have h : B.read hm' = A.read hm := by simp only [Place.read,hB]
  exact hn (h ▸ B.eqn_zero hm' (by omega))

def locus (p : Data x k l) : Set (Point X) :=
  support p.cubic ∪ support p.quad

theorem SimplePair.finite (h : SimplePair p) : (locus p).Finite :=
  (h.cubic.finite (by decide)).union (h.quad.finite (by decide))

theorem SimplePair.separate (h : SimplePair p) (hr : 2 < 2 * g + n) :
    Disjoint (support p.cubic) (support p.quad) := support_disjoint hr le_rfl h.apart

def sites (b : Normalized.Comparison P Q a) : Set (Point G.prestable.curve) :=
  locus b.first ∪ locus b.second ∪ locus b.common ∪ locus b.transported ∪ locus Q.norm.data

theorem Aligned.finite {b : Normalized.Comparison P Q a} (h : Aligned b) :
    (sites b).Finite :=
  (((h.first.finite.union h.second.finite).union h.common.finite).union
    h.transported.finite).union h.target.finite

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
