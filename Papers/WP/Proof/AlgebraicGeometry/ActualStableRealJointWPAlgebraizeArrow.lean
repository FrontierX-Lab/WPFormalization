import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeRing
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineArrow

/-! Lift one matched pair of affine opens to a morphism over the complex base. -/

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

variable {U : Y.prestable.curve.Opens} {V : Z.prestable.curve.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen V)
local notation "ev" => actualMarkedOpenEvaluation

def Represents (f : Surface hr Y → Surface hr Z) {W : Scheme.{0}}
    (u : W ⟶ (X)) (a : W ⟶ (T)) : Prop :=
  a ≫ (q) = u ≫ (p) ∧ ∀ (x : M) (v : k₀ ⟶ W), v ≫ u = x.point → v ≫ a = (f x).point

open PencilLift.ChartTransfer

include hU hV in
omit [Smooth Z.prestable.projection] in
theorem affine_represents (hf : ∀ x, site x ∈ U → site (f x) ∈ V)
    (hl : ∀ t : Γ(T,V), ∃ s : Γ(X,U), ∀ x, site x ∈ U → readSection s x = readSection t (f x)) :
    ∃ a : U.toScheme ⟶ (T), Represents f U.ι a := by
  obtain ⟨r,hr'⟩ := pull_ring hU hf hl
  refine ⟨arrow hV hU r.hom,arrow_ground hV hU r.hom (q) (p) ?_,?_⟩
  · intro t
    apply eval_ext hU hr
    intro x hx
    change ev x.point U _ (r _) = _
    rw [hr' x hx,actualMarkedOpenEvaluation_ground (q) (f x).point (f x).ground,
      actualMarkedOpenEvaluation_ground (p) x.point x.ground]
  intro x v hv
  have hx : site x ∈ U := by
    change x.point (o) ∈ U
    rw [← hv]
    exact (v (o)).property
  let s := affineTargetSectionMap x.point (eq_top_iff.mpr (in_open.mp hx))
  let t := affineTargetSectionMap (f x).point (eq_top_iff.mpr (in_open.mp (hf x hx)))
  have he : v ≫ hU.isoSpec.hom = Spec.map s := by
    apply (cancel_mono hU.fromSpec).mp
    rw [specMap_affineTargetSectionMap x.point _ hU,← hU.isoSpec_inv_ι,Category.assoc,
      Iso.hom_inv_id_assoc,hv]
  have hg : CommRingCat.ofHom r.hom ≫ s = t :=
    CommRingCat.hom_ext (RingHom.ext (hr' x hx))
  rw [arrow,← Category.assoc,he,← Spec.map_comp_assoc,hg]
  exact specMap_affineTargetSectionMap (f x).point _ hV

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
