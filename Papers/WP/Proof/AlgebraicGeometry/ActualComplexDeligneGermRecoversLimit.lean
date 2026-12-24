import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCommonCutoff
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexLocalChartPointLimit

/-! Continuity of the inverse of a relative analytic chart along affine point limits. -/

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

theorem FamilyGerm.recovers_limit (h : FamilyGerm (P := P) (j := j) H r q)
    {I : Type} {l : Filter I} {S : Scheme.{0}} [IsAffine S] (f : S ⟶ X)
    {a : I → Point S} {b : Point S} (ha : PointLimit a l b) (hb : b ≫ f = H q)
    (he : ∀ᶠ i in l, (a i ≫ f) ≫ pr ≫ (P.family j).ground = 𝟙 _) :
    Tendsto (fun i => r (a i ≫ f)) l (𝓝 q) ∧
      ∀ᶠ i in l, H (r (a i ≫ f)) = a i ≫ f := by
  obtain ⟨_, hr₁, U, hU, u, hu, A, p, hp, _, ht, hg⟩ := h
  have hb' : b ≫ f = A.point (p q) ≫ u := hb.trans hg.self_of_nhds.2.symm
  obtain ⟨c, hc, hd⟩ := ha.open_lift (pullback.fst f u) (pullback.lift_fst _ _ hb')
  let t := fun i => c i ≫ pullback.snd f u
  have ht₁ : PointLimit t l (A.point (p q)) := by
    have h := hc.comp (pullback.snd f u)
    rw [pullback.lift_snd] at h
    exact h
  have ht₂ : ∀ᶠ i in l, t i ≫ u = a i ≫ f := by
    filter_upwards [hd] with i hi
    rw [show t i = c i ≫ pullback.snd f u from rfl, Category.assoc,
      ← pullback.condition, ← Category.assoc, hi]
  have ht₃ : ∀ᶠ i in l, t i ≫ u ≫ pr ≫ (P.family j).ground = 𝟙 _ := by
    filter_upwards [he, ht₂] with i hi hi'
    rw [← Category.assoc, hi', hi]
  obtain ⟨ha₁, ha₂⟩ := A.recovers_limit hg.self_of_nhds.1 ht₁ ht₃
  let v := fun i => p.symm (A.read (t i))
  have hv : Tendsto v l (𝓝 q) := by
    have h' := ht.continuousAt.tendsto.comp ha₁
    rw [p.left_inv hp] at h'
    exact h'
  have hq : ∀ᶠ i in l, H (v i) = a i ≫ f := by
    filter_upwards [hv.eventually hg, ha₂, ht₂,
      ha₁.eventually (p.open_target.eventually_mem (p.map_source hp))] with i hi hi' hi₁ hi₂
    have ht' : p (v i) = A.read (t i) := p.right_inv hi₂
    rw [← hi.2, ht', ← hi'.2, hi₁]
  have hr₂ : ∀ᶠ i in l, v i = r (a i ≫ f) := by
    filter_upwards [hq, hv.eventually hr₁] with i hi hi'
    rw [← hi]
    exact hi'.symm
  refine ⟨hv.congr' hr₂, ?_⟩
  filter_upwards [hr₂, hq] with i hi hi'
  rw [← hi, hi']

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
