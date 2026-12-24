import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRadiusExchange

/-! Three independent localizations suffice. In the first two
partitions the original zeros and poles are central. In the last
partition only the common auxiliary zeros and poles are central. -/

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

namespace Normalized

variable {g n k l u v d e : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {D : Cut F 3 u} {E : Cut F 2 v}


open FibreIntegral FibreIntegral.Relative.Density
variable {c w : ℂ} {a : F ≅ G} {P : Resolved x k l c} {Q : Resolved y k l w}
    {A B : Display d} {z z' : Model d}

inductive Staged (P : Resolved x k l c) (Q : Resolved y k l w) (a : F ≅ G)
    (A B : Display d) (z z' : Model d) : Prop
  | disks {ι : Type} [Fintype ι] {C : Plane.Cover ι}
      {Ω : ι → ℂ → ℝ} (hΩ : ∀ i, Continuous (Ω i))
      (hn : ∀ i z, 0 ≤ C.weight i i z) (b : Comparison P Q a)
      (s s' r : Plane.Field C)
      (left : Exchange b.transported b.first b.common (A.slice z)
        (Slice.plane C.tests s.asTest r.asTest hΩ))
      (right : Exchange Q.norm.data b.second b.common (B.slice z')
        (Slice.plane C.tests s'.asTest r.asTest hΩ))
      (e : Plane.Formula C.tests Ω b.transported Q.norm.data b.h.D b.h.E
        s.asTest s'.asTest r.asTest)

theorem Staged.overlap (h : Staged P Q a A B z z') :
    Overlap P.norm.data Q.norm.data a (A.potential z) (B.potential z') := by
  cases h with
  | disks hΩ hn b s s' r left right e =>
    have hc : Good b.common.cubic := b.commonD.symm ▸ b.h.goodD
    have hq : Good b.common.quad := b.commonE.symm ▸ b.h.goodE
    have hu : b.transported.Allowed b.common.cubic b.common.quad := by
      rw [b.commonD,b.commonE]
      exact b.h.src
    have hv : Q.norm.data.Allowed b.common.cubic b.common.quad := by
      rw [b.commonD,b.commonE]
      exact b.h.tgt
    rw [A.read z,B.read z',left.normalized b.allowed₁ hu b.good₁.1 b.good₁.2 hc hq b.one₁,
      right.normalized b.allowed₂ hv b.good₂.1 b.good₂.2 hc hq b.one₂,
      Slice.plane_height _ _ _ hΩ hn, Slice.plane_height _ _ _ hΩ hn]
    simp only [b.commonD,b.commonE]
    exact Overlap.common _ b.h _ _ _ (e.localize hΩ hn)

end Normalized

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
