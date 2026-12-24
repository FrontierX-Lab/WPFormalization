import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropLogarithmic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSmoothRepresentatives
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGeometricPsiFour

/-! Compute the actual logarithmic degree on the four-point sphere by forgetting a marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

local notation "r₃" => (show 2 < 2 * 0 + 3 from by decide)
local notation "r₄" => (show 2 < 2 * 0 + 4 from by decide)
local notation "d₄" => (![1,0,0,0] : Fin 4 → ℕ)


theorem four_log_monomial {A : Type} [CommRing A] (κ : A) (p : Fin 4 → A)
    (h : κ = p 0) :
    AtlasUnion.monomial 1 (0 : Fin 4 → ℕ) A κ p =
      AtlasUnion.monomial 0 d₄ A κ p := by
  simp [AtlasUnion.monomial,h,Fin.prod_univ_succ]


open Forget.Descent AtlasUnion

open scoped DirectSum

theorem trivial_pull {I J B : Type} [CommRing B] {d : ℕ}
    {C : OpenSmoothChartArrows I J (Fin d → ℝ)} {L : OpenComplexLineFrames C}
    (t : OpenComplexLineConnection C L) (q : C.evenCohomologyRing →+* B)
    (ht : Subsingleton (C.evenClass 1)) (x y : B) (h : x = q t.inEvenRing + y) : x = y := by
  let _ := C.evenCohomologyCommRing
  let _ : ∀ i, AddCommGroup (C.evenClass i) := fun _ => inferInstance
  have he : t.inEvenRing = 0 := by
    unfold OpenComplexLineConnection.inEvenRing
    rw [ht.elim t.firstChernQuotient 0]
    exact map_zero (DirectSum.of C.evenClass 1)
  exact h.trans (by rw [he,q.map_zero,zero_add])

theorem four_from_germ {κ : Type} {Z : κ → Family 0 4}
    [∀ j, LocallyOfFiniteType (Z j).ground]
    {Q : Pieces Z 1} {S : Q.Pairs}
    {B : DetFrames Q} (w : LogConnection S B) (b : Connections S)
    (hp : w.inEvenRing = (b 0).inEvenRing)
    (hz : StableMarkedFamilyOver.chartAtlas Z) {m : ℕ} (V : Q.FiniteCover m) :
    actualMixed r₄ 1 (0 : Fin 4 → ℕ) = actualMixed r₄ 0 d₄ := by
  rw [actualMixed_atlas r₄ S hz V w b,actualMixed_atlas r₄ S hz V w b]
  exact congrArg ((realDiagram S).integrateEven _ (V.pair S))
    (@four_log_monomial _ (realDiagram S).evenCohomologyCommRing w.inEvenRing
      (fun i => (b i).inEvenRing) hp)

theorem four_log_degree : actualMixed r₄ 1 (0 : Fin 4 → ℕ) = 1 := by
  let _ := finiteType r₃
  let _ := finiteType r₄
  have he := @trivial_pull _ _ _ (realDiagram (Drop.arrows r₃)).evenCohomologyCommRing
    _ _ _ (logarithmicConnection r₃) (Drop.markedProjection r₃).map.pull trinion_vanish
    _ _ (Drop.logarithmic_pull r₃)
  exact (four_from_germ (Drop.sourceLog r₃) (Drop.sourceConnections r₃) he
    (atlas r₄) (Drop.cover r₃)).trans FourMarked.actual_four

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
