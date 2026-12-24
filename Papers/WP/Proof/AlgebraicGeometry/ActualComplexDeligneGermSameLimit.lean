import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGermRecoversLimit

/-! Limits in two total-space charts agree whenever the same points occur in both. -/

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

variable {H : Model d × ℂ → Point (P.family j).family.prestable.curve}
    {r : Point (P.family j).family.prestable.curve → Model d × ℂ}
    {q : Model d × ℂ}

theorem FamilyGerm.affine_limit (h : FamilyGerm (P := P) (j := j) H r q)
    {I : Type} {l : Filter I} {a : I → Total} (ha : Tendsto a l (𝓝 q)) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ X) (b : I → Point U) (v : Point U),
      PointLimit b l v ∧ v ≫ u = H q ∧ ∀ᶠ i in l, b i ≫ u = H (a i) := by
  obtain ⟨_, _, U, hU, u, hu, A, p, _, hp, _, hg⟩ := h
  refine ⟨U, hU, u, fun i => A.point (p (a i)), _, ?_, hg.self_of_nhds.2,
    (ha.eventually hg).mono fun _ h' => h'.2⟩
  intro t
  exact ((A.analytic _ hg.self_of_nhds.1).self_of_nhds t).continuousAt.tendsto.comp
    (hp.continuousAt.tendsto.comp ha)

theorem FamilyGerm.same_limit {G : Total → Place} {s : Place → Total} {q' : Total}
    (h : FamilyGerm (P := P) (j := j) H r q) (h' : FamilyGerm (P := P) (j := j) G s q')
    {I : Type} {l : Ultrafilter I} {a b : I → Total} (ha : Tendsto a l (𝓝 q))
    (hb : Tendsto b l (𝓝 q')) (he : ∀ᶠ i in (l : Filter I), H (a i) = G (b i)) :
    H q = G q' := by
  let _ := (P.family j).family.prestable.proper
  obtain ⟨U, hU, u, c, v, hc, hv, hv'⟩ := h.affine_limit ha
  obtain ⟨V, hV, v', d', w, hd, hw, hw'⟩ := h'.affine_limit hb
  rw [← hv, ← hw]
  apply separated_pair_limit (pr) u v' hc hd
  filter_upwards [he, hv', hw'] with i hi h₁ h₂
  rw [h₁, h₂, hi]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
