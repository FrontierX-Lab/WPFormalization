import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDisplayFormula
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDisplay
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormalizedOverlap

/-! Compare two supported displays over a single fibre. The chart sets
need neither be equal nor be embedded in one another. -/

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

abbrev Comparison.transported (b : Comparison P Q a) :=
  P.norm.data.move a y b.h.cubic b.h.quad

inductive Meeting (P : Resolved x k l c) (Q : Resolved y k l w) (a : F ≅ G)
    (A B : Display d) (z z' : Model d) : Prop
  | disks {ι : Type} [Fintype ι] {C : Plane.Cover ι}
      {V : Type} [AddCommGroup V] [Module ℝ V]
      {Ω : ι → ℂ → ℝ} (T : Plane.Tests C V) (hΩ : ∀ i, Continuous (Ω i))
      (hn : ∀ i z, 0 ≤ C.weight i i z) (b : Comparison P Q a)
      (s s' t t' r : V)
      (left : Match (A.slice z) (Slice.plane T s t hΩ))
      (right : Match (B.slice z') (Slice.plane T s' t' hΩ))
      (f : Plane.Formula T Ω b.first b.common b.transported.cubic b.transported.quad t r s)
      (g : Plane.Formula T Ω b.second b.common Q.norm.data.cubic Q.norm.data.quad t' r s')
      (e : Plane.Formula T Ω b.transported Q.norm.data b.h.D b.h.E s s' r)

theorem Meeting.overlap (h : Meeting P Q a A B z z') :
    Overlap P.norm.data Q.norm.data a (A.potential z) (B.potential z') := by
  cases h with
  | disks T hΩ hn b s s' t t' r left right f g e =>
    rw [A.read z,B.read z',left.equal,right.equal,
      Slice.plane_height T s t hΩ hn,Slice.plane_height T s' t' hΩ hn]
    exact b.overlap (T.energy hΩ) s s' t t' r (f.localize hΩ hn)
      (g.localize hΩ hn) (e.localize hΩ hn)

end Normalized

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
