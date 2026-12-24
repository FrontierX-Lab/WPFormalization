import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionRegularDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionLocal

/-! Analytic position in an arbitrary coordinate on the smooth old curve. -/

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

namespace Projection

open Fibre

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

def atPoint (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {x : Model d} (e : F.onChart i z = x) {C : StableMarkedCurveFamily k g n}
    (u : P.curve (F.onIndex i) x ⟶ C) : Point C.prestable.curve :=
  (F.fixed i hz (eqToHom (congrArg (P.curve (F.onIndex i)) e) ≫ u)).point

theorem atPoint_position (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {x : Model d} (e : F.onChart i z = x) {C : StableMarkedCurveFamily k g n}
    (u : P.curve (F.onIndex i) x ⟶ C) :
    F.atPoint i hz e u ≫ u.iso.inv ≫
      pullback.fst (P.family (F.onIndex i)).family.prestable.projection
        ((P (F.onIndex i)).coordinates.point x) = (F i).point z ≫ F.position i := by
  subst x
  rw [atPoint,eqToHom_refl,Category.id_comp]
  exact F.fixed_position i hz u

variable (hr) (F : Projection (stableSystem hr) Q P)

theorem position_in_chart (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (f : Model 1 → Model e) (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = z)
    (hn : fderiv ℂ f 0 ≠ 0) (hc : F.onChart i ∘ f =ᶠ[𝓝 0] fun _ => F.onChart i z)
    {U : Scheme.{0}} [IsAffine U] (l : U ⟶ C.prestable.curve) [IsOpenImmersion l]
    (A : LocalChart (l ≫ C.prestable.projection) 1) {w : Model 1} (hw : w ∈ A.domain)
    (hy : A.point w ≫ l = (F.fixed i hz u).point) :
    ∃ g : Model 1 → Model 1, AnalyticAt ℂ g 0 ∧ g 0 = w ∧ fderiv ℂ g 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, g t ∈ A.domain ∧ ∃ (ht : f t ∈ (Q i).coordinates.domain)
        (h : F.onChart i (f t) = F.onChart i z), F.atPoint i ht h u = A.point (g t) ≫ l := by
  let j := F.onIndex i
  let B := (P j).coordinates
  let x := F.onChart i z
  let _ : IsAffine (P.family j).base := (P j).affine
  let _ : IsClosedImmersion (B.point x) := isClosedImmersion_of_comp_eq_id
    (P.family j).ground (B.point x) (B.ground_eq (F.mapsChart i hz))
  let r := u.iso.inv ≫ pullback.fst (P.family j).family.prestable.projection (B.point x)
  let _ : IsClosedImmersion r := by unfold r; infer_instance
  let a := (F i).point ∘ f
  have ha : AnalyticPoints a 0 := precompose ((F i).regular _ (hf₀.symm ▸ hz)) hf
  have hd : ∀ᶠ t in 𝓝 0, f t ∈ (Q i).coordinates.domain :=
    hf.continuousAt.eventually ((Q i).coordinates.isOpen.eventually_mem (hf₀.symm ▸ hz))
  have hm : ∀ᶠ t in 𝓝 0, ∃ b : Point C.prestable.curve,
      a t ≫ F.position i = b ≫ r ∧ b ≫ C.prestable.projection = 𝟙 _ := by
    filter_upwards [hc,hd] with t ht h
    exact ⟨F.atPoint i h ht u,(F.atPoint_position i h ht u).symm,(F.fixed i h _).section_eq⟩
  have h₀ : a 0 = (F i).point z := congrArg (F i).point hf₀
  have hy' : a 0 ≫ F.position i = A.point w ≫ l ≫ r := by
    rw [h₀,← Category.assoc,hy]
    exact (F.fixed_position i hz u).symm
  obtain ⟨g,hg,hg₀,hg',hv⟩ := Position.immersed_chart (F.position i) r l
    C.prestable.projection ha hm A hw hy' (by
      rw [h₀]
      exact F.arc_motion hr he hY hZ i hz u f hf hf₀ hn hc ha)
  refine ⟨g,hg,hg₀,hg',?_⟩
  filter_upwards [hv,hc,hd] with t ht h h'
  exact ⟨ht.1,h',h,(cancel_mono r).mp
    ((F.atPoint_position i h' h u).trans (ht.2.trans (Category.assoc _ _ _).symm))⟩

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
