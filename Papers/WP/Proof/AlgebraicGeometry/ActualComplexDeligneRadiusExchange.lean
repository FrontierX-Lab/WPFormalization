import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreTestFunctions
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRadiusChange

/-! Switching to an auxiliary divisor on a fresh partition, with
regularization radii reduced where necessary before making the switch. -/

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

variable {α β : Type} [Fintype α] [Fintype β]
    {r r' : Data x u v} {L : Slice α} {U : Slice β}

inductive Exchange (p : Data x k l) (r r' : Data x u v) (L : Slice α) (U : Slice β) : Prop
  | disks {ι : Type} [Fintype ι] {C : Plane.Cover ι}
      {Ω : ι → ℂ → ℝ} (hΩ : ∀ i, Continuous (Ω i))
      (hn : ∀ i z, 0 ≤ C.weight i i z) (s t t' : Plane.Field C)
      (src : Resize L (Slice.plane C.tests s.asTest t.asTest hΩ))
      (tgt : Match U (Slice.plane C.tests s.asTest t'.asTest hΩ))
      (f : Plane.Formula C.tests Ω r r' p.cubic p.quad t.asTest t'.asTest s.asTest)

theorem Exchange.equal (b : Exchange p r r' L U)
    (h : p.Allowed r.cubic r.quad) (j : p.Allowed r'.cubic r'.quad)
    (hc : Good r.cubic) (hq : Good r.quad)
    (hc' : Good r'.cubic) (hq' : Good r'.quad) :
    L.height - logSq (incoming h) = U.height - logSq (incoming j) := by
  cases b with
  | disks hΩ hn s t t' src tgt f =>
    rw [src.equal, tgt.equal, Slice.plane_height _ _ _ hΩ hn, Slice.plane_height _ _ _ hΩ hn]
    exact Energy.auxiliary (f.localize hΩ hn) h j hc hq hc' hq'

theorem Exchange.normalized (b : Exchange p r r' L U)
    (h : p.Allowed r.cubic r.quad) (j : p.Allowed r'.cubic r'.quad)
    (hc : Good r.cubic) (hq : Good r.quad)
    (hc' : Good r'.cubic) (hq' : Good r'.quad) (ht : incoming h = 1) :
    L.height = U.height - logSq (incoming j) := by
  rw [← b.equal h j hc hq hc' hq',ht,logSq,Units.val_one,map_one,Real.log_one,sub_zero]

end Normalized

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
