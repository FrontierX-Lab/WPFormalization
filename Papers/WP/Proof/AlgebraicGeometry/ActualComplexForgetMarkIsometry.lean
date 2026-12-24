import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkAgrees
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkCover

/-! A pointwise isomorphism transports the squared norm and a coefficient together. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}



variable [∀ a, LocallyOfFiniteType (Z a).ground] {V : Q.Pairs}
    (m : Hermitian.Metric (line V 0))

theorem metric_iso {i j : Index Z} {x y : Model e}
    (hx : x ∈ (Q i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain)
    (a : Q.curve i x ⟶ Q.curve j y) {u v : ℂ}
    (h : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (markedCotangentTransition a 0 ((Q i).frames 0) ((Q j).frames 0)).val * u = v) :
    m.normSq i x * Complex.normSq u = m.normSq j y * Complex.normSq v := by
  obtain ⟨w, hw, _⟩ := realizes_iso V hx hy a
  let b : Arrow V := ⟨i,j,x,y,w,hx,hy,hw.1,hw.2.1⟩
  have hm := m.compatible b x b.branch.center
  have he : (line V 0).changeFrame b x = factor V i j 0 w := by
    rw [(marked V).changeFrame_eq 0 (frames V 0) b b.branch.center]
    exact congrArg (factor V i j 0) b.branch.at_center
  have ha : (diagram V).arrow b x = y := b.branch.maps_center
  rw [ha,he,factor_point hx hy a hw 0,scalarOf,complexPointEval,
    Scheme.Hom.id_appTop,Category.id_comp] at hm
  change m.normSq i x = _ * m.normSq j y at hm
  rw [hm,← h,map_mul]
  ring

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
