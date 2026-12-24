import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneResidualGerm

/-! A bounded branch of the logarithm has zero residual on nearby fibres. -/

noncomputable section
set_option autoImplicit false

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


namespace System

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {l : Fin (n + 1)} {V : Q.Pairs} (m : Hermitian.Metric (line V l))

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

open Plane

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

theorem residual_pair (v q : Fin S.size → Model e → ℝ)
    (hv : S.CompatibleLog R hx he hY hZ m v) (hq : S.CompatibleLog R hx he hY hZ m q)
    (hp : ∀ i z, z ∈ (K i) → InFrame m (I i) (v i) ((L i) (x, z)) ∨
      InFrame m (I i) (q i) ((L i) (x, z)))
    {A : Relative.Curvature (U)} (ha : S.Framed R hx he hY hZ m A) :
    ∃ b : ℝ, ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → η 0 = 0 →
      Retains η b → ∃ g f : Relative.Field (U), (U).Separate g A f ∧
        (∀ i z, z ∈ (K i) → g.val i =ᶠ[𝓝 (x, z)] (η ∘ v i) ∘ (L i)) ∧
        (∀ i z, z ∈ (K i) → f.val i =ᶠ[𝓝 (x, z)] (η ∘ q i) ∘ (L i)) ∧
        ∀ᶠ y in 𝓝 x, ∀ i z, (y, z) ∈ tsupport ((U).weight i i) →
          ((∀ᶠ w in 𝓝 z, ‖v i ((L i) (y, w))‖ < b) ∧
            ((Display.full g A f).slice y).residual i z = 0) ∨
          ((∀ᶠ w in 𝓝 z, ‖q i ((L i) (y, w))‖ < b) ∧
            ((Display.full f A g).slice y).residual i z = 0) := by
  obtain ⟨r,hr⟩ := S.bounded_pair R hx he hY hZ m v q hp
  obtain ⟨s,hs⟩ := S.prescribed_pair R hx he hY hZ m v q hv hq hp A
    (ha.reading S R hx he hY hZ m)
  refine ⟨max r s,?_⟩
  intro η hη hc h₀ hb
  obtain ⟨g,f,hsep,hg,hf⟩ := hs η hη hc h₀ (hb.mono (le_max_right _ _))
  refine ⟨g,f,hsep,hg,hf,eventually_all.mpr ?_⟩
  intro i
  let small (v : Model e → ℝ) (g f : Relative.Field (U)) (p : Model d × ℂ) :=
    (∀ᶠ w in 𝓝 p.2, ‖v ((L i) (p.1, w))‖ < max r s) ∧
      ((Display.full g A f).slice p.1).residual i p.2 = 0
  apply support_slice ((U).compact i) (fun p => small (v i) g f p ∨ small (q i) f g p)
  intro z hz
  have hz' : z ∈ (K i) := ball_subset_closedBall
    (ball_subset_ball (S.disk i).small_lt.le ((S.motion R hx he hY hZ).inner i hz))
  rcases hr i z hz' with ⟨h,ht⟩ | ⟨h,ht⟩
  · exact (S.residual_germ R hx he hY hZ m ha f hz' hb h
      (ht.trans_le (le_max_left _ _)) (hg i z hz')).mono fun _ => Or.inl
  exact (S.residual_germ R hx he hY hZ m ha g hz' hb h
    (ht.trans_le (le_max_left _ _)) (hf i z hz')).mono fun _ => Or.inr

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
