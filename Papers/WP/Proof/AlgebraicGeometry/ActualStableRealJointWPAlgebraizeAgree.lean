import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeArrow

/-! Closed points detect agreement of the lifts on all scheme-theoretic overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {Y Z : Physical.Object g n} [Smooth Y.prestable.projection] [Smooth Z.prestable.projection]
    {f : Surface hr Y → Surface hr Z}
local notation "X" => Y.prestable.curve
local notation "T" => Z.prestable.curve
local notation "p" => Y.prestable.projection
local notation "q" => Z.prestable.projection
local notation "M" => Surface hr Y
local notation "N" => Surface hr Z

variable {W : Scheme.{0}} {u : W ⟶ Y.prestable.curve} {a b : W ⟶ Z.prestable.curve}

omit [Smooth Y.prestable.projection] [Smooth Z.prestable.projection] in
theorem restrict_represents (ha : Represents f u a) {W' : Scheme.{0}} (k : W' ⟶ W) :
    Represents f (k ≫ u) (k ≫ a) := by
  refine ⟨by rw [Category.assoc,ha.1,Category.assoc],?_⟩
  intro x v hv
  rw [← Category.assoc] at hv ⊢
  exact ha.2 x (v ≫ k) hv

omit [Smooth Z.prestable.projection] in
theorem represents_unique [IsOpenImmersion u] (ha : Represents f u a) (hb : Represents f u b) :
    a = b := by
  let _ := Y.prestable.lfp
  let _ := Z.prestable.proper
  let _ := Moving.integral Y
  let _ := isReduced_of_isOpenImmersion u
  let _ : LocallyOfFiniteType (a ≫ (q)) := by rw [ha.1]; infer_instance
  refine AlgebraicGeometry.ext_of_apply_eq (q) Set.univ isOpen_univ.isLocallyClosed dense_univ
    ?_ (ha.1.trans hb.1.symm)
  intro w _ hw
  let t := pointOfClosedPoint (u ≫ (p)) w hw
  let x : Surface hr Y := ⟨t ≫ u,by rw [Category.assoc]; exact pointOfClosedPoint_comp _ _ _⟩
  have he : t ≫ a = t ≫ b := (ha.2 x t rfl).trans (hb.2 x t rfl).symm
  have hg := congrArg (fun v : k₀ ⟶ (T) => v (o)) he
  change a (t (o)) = b (t (o)) at hg
  rwa [show t (o) = w from pointOfClosedPoint_apply _ _ _ _] at hg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
