import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchMotion

/-! Read sections over any open part of the universal curve directly in the
source atlas. Evaluating along the moving sheets recovers the same scalar
on both sides of every overlap. -/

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


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

def observed (v : Model e) : Point (P.family j).family.prestable.curve :=
  D.route R hx v ≫ D.place R

theorem observed_at {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    D.observed R hx (D.a z) =
      D.disk.point z ≫ pullback.fst (P.family j).family.prestable.projection
        ((P j).coordinates.point x) :=
  D.route_at R hx hz

variable {T : Scheme.{0}} (u : T ⟶ (P.family j).family.prestable.curve) [IsOpenImmersion u]

theorem observed_lift {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (t : Point T) (ht : t ≫ u = D.observed R hx (D.a z)) :
    ∃ b : Model e → Point T, AnalyticPoints b (D.a z) ∧
      ∀ᶠ v in 𝓝 (D.a z), b v ≫ u = D.observed R hx v := by
  let _ := (A).affine
  let _ := (P J).affine
  obtain ⟨W,hW,l,r,b,hl,hb,hw⟩ := Position.immersed_lift (D.place R) (𝟙 _) u
    (D.route_analytic R hx hz) (Eventually.of_forall fun _ => ⟨_,(Category.comp_id _).symm⟩)
    t (by rw [Category.comp_id]; exact ht.symm)
  rw [Category.comp_id] at hl
  refine ⟨fun v => b v ≫ r,hb.comp r,?_⟩
  filter_upwards [hw] with v hv
  rw [Category.assoc,← hl,← Category.assoc,hv]
  rfl

open scoped Classical in
def readSection {U : T.Opens} (s : Γ(T,U)) (v : Model e) : ℂ :=
  if h : ∃ t : Point T, t ≫ u = D.observed R hx v ∧ ⊤ ≤ t ⁻¹ᵁ U then
    actualMarkedOpenEvaluation h.choose U h.choose_spec.2 s
  else 0

theorem readSection_eq {U : T.Opens} (s : Γ(T,U)) {v : Model e}
    (t : Point T) (ht : t ≫ u = D.observed R hx v) (h : ⊤ ≤ t ⁻¹ᵁ U) :
    D.readSection R hx u s v = actualMarkedOpenEvaluation t U h s := by
  have he : ∃ a : Point T, a ≫ u = D.observed R hx v ∧ ⊤ ≤ a ⁻¹ᵁ U := ⟨t,ht,h⟩
  have h' : t = he.choose := (cancel_mono u).mp (ht.trans he.choose_spec.1.symm)
  rw [readSection,dite_eq_left he]
  subst t
  rfl

theorem readSection_analytic {U : T.Opens} (s : Γ(T,U)) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) D.disk.r) (t : Point T)
    (ht : t ≫ u = D.observed R hx (D.a z)) (h : ⊤ ≤ t ⁻¹ᵁ U) :
    AnalyticAt ℂ (D.readSection R hx u s) (D.a z) := by
  have hs : Set.range t ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨a,rfl⟩
    exact h (show a ∈ (⊤ : Scheme.Opens k) from trivial)
  let l := IsOpenImmersion.lift U.ι t hs
  have hl : l ≫ U.ι ≫ u = D.observed R hx (D.a z) := by
    rw [← Category.assoc,show l ≫ U.ι = t from IsOpenImmersion.lift_fac _ _ _,ht]
  obtain ⟨b,hb,he⟩ := D.observed_lift R hx (U.ι ≫ u) hz l hl
  have ha := (show RegularNear _ (D.a z) from hb).self_of_nhds (U.topIso.inv s)
  refine ha.congr ?_
  filter_upwards [he] with v hv
  have ho : ⊤ ≤ (b v ≫ U.ι) ⁻¹ᵁ U := by simp
  rw [D.readSection_eq R hx u s (b v ≫ U.ι) ((Category.assoc _ _ _).trans hv) ho,
    actualMarkedOpenEvaluation_factorization _ _ _ _ rfl]
  rfl

variable (E : Patch F (P.curve j x)) (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection] [∀ a, SmoothOfRelativeDimension d (Y a).ground]

include he hY hZ in
theorem observed_change {z : ℂ} (hz : z ∈ D.disk.overlap E.disk) :
    ∀ᶠ w in 𝓝 (x,z), E.observed R hx
      (E.sheet R hx he hY hZ (D.cross E R hx he hY hZ w)) =
      D.observed R hx (D.sheet R hx he hY hZ w) :=
  (D.cross_overlap E R hx he hY hZ hz).2

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
