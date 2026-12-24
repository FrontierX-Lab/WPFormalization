import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceGerm

/-! Total-space coordinates and their inverse remain valid on nearby fibres. -/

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

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

def FamilyGerm (H : Total → Place) (r : Place → Total) (q : Total) : Prop :=
  (∀ᶠ w in 𝓝 q, w.1 ∈ (P j).coordinates.domain ∧
    H w ≫ pr = (P j).coordinates.point w.1) ∧
  (r ∘ H =ᶠ[𝓝 q] id) ∧
  ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ X) (_ : IsOpenImmersion u)
    (A : LocalChart (u ≫ pr ≫ (P.family j).ground) (d + 1))
    (p : OpenPartialHomeomorph Total (Model (d + 1))),
    q ∈ p.source ∧ AnalyticAt ℂ p q ∧ AnalyticAt ℂ p.symm (p q) ∧
      ∀ᶠ t in 𝓝 q, p t ∈ A.domain ∧ A.point (p t) ≫ u = H t

variable {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "K" i => Patch.recover (S.patch i) R hx he hY hZ

theorem family_germ (i : Fin S.size) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (S.disk i).r) :
    ∀ᶠ q in 𝓝 (x,z), FamilyGerm (P := P) (j := j) (H i) (K i) q := by
  obtain ⟨U,hU,u,hu,A,p,hp,ha,hb,hc⟩ := (S.patch i).neighborhood R hx he hY hZ hz
  have hq := (continuous_fst.tendsto (x,z)).eventually ((P j).coordinates.isOpen.eventually_mem hx)
  have hg := (S.patch i).family_base R hx he hY hZ hz
  have hr := (S.patch i).recover_near R hx he hY hZ hz
  filter_upwards [(hq.and hg).eventually_nhds, hr.eventuallyEq_nhds,
    p.open_source.eventually_mem hp, ha.eventually_analyticAt,
    ha.continuousAt.eventually hb.eventually_analyticAt, hc.eventually_nhds]
    with q h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁,h₂,U,hU,u,hu,A,p,h₃,h₄,h₅,h₆⟩

theorem family_germs :
    ∀ᶠ y in 𝓝 x, ∀ i z, z ∈ closedBall (0 : ℂ) (S.disk i).r →
      FamilyGerm (P := P) (j := j) (H i) (K i) (y,z) := by
  apply eventually_all.mpr
  intro i
  have h := compact_germ (isCompact_closedBall _ _)
    (fun _ hz => S.family_germ R hx he hY hZ i hz)
  exact h.mono fun y hy z hz => (hy z hz).self_of_nhds

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
