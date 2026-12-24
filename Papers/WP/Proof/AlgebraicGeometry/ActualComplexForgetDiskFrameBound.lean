import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFrameCut
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskField
/-! Uniform truncation on a finite system of compact disk images. -/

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

namespace System

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]

include R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))


omit [∀ i, SmoothOfRelativeDimension d (Y i).ground] in
theorem bounded_pair (f g : Fin S.size → Model e → ℝ)
    (h : ∀ i z, z ∈ (K i) → InFrame m (I i) (f i) ((L i) (x, z)) ∨
      InFrame m (I i) (g i) ((L i) (x, z))) :
    ∃ r : ℝ, ∀ i z, z ∈ (K i) →
      (InFrame m (I i) (f i) ((L i) (x, z)) ∧ ‖f i ((L i) (x, z))‖ < r) ∨
      (InFrame m (I i) (g i) ((L i) (x, z)) ∧ ‖g i ((L i) (x, z))‖ < r) := by
  have aux (i : Fin S.size) : ∃ r : ℝ, ∀ z ∈ (K i),
      (InFrame m (I i) (f i) ((L i) (x, z)) ∧ ‖f i ((L i) (x, z))‖ < r) ∨
      (InFrame m (I i) (g i) ((L i) (x, z)) ∧ ‖g i ((L i) (x, z))‖ < r) := by
    have hk : IsCompact ((fun z => (L i) (x, z)) '' (K i)) := by
      apply (isCompact_closedBall _ _).image_of_continuousOn
      intro z hz
      exact (((S.patch i).sheet_near R hx he hY hZ hz).1.continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    obtain ⟨r, hr⟩ := Relative.bounded_choice hk
      (A := InFrame m (I i) (f i)) (B := InFrame m (I i) (g i))
      (f := f i) (g := g i) (by
        rintro _ ⟨z, hz, rfl⟩
        exact (h i z hz).imp (fun a => ⟨a, a.smooth.continuousAt⟩)
          (fun b => ⟨b, b.smooth.continuousAt⟩)) (fun _ a => a.near) (fun _ b => b.near)
    exact ⟨r, fun z hz => hr _ ⟨z, hz, rfl⟩⟩
  choose r hr using aux
  obtain ⟨b, hb⟩ := (Set.finite_range r).bddAbove
  refine ⟨b, fun i z hz => ?_⟩
  have hi : r i ≤ b := hb (Set.mem_range_self i)
  exact (hr i z hz).imp (fun a => ⟨a.1, a.2.trans_le hi⟩) (fun a => ⟨a.1, a.2.trans_le hi⟩)

omit [∀ i, LocallyOfFiniteType (Z i).ground] in
theorem field_of_compatible (f : Fin S.size → Model e → ℝ)
    (hf : ∀ i z, z ∈ (K i) → ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (f i ∘ (L i)) p)
    (hi : ∀ i j z, z ∈ ((U).change i j).coord.source →
      ∀ᶠ p in 𝓝 (x, z), f i ((L i) p) = f j ((L j) (((U).change i j).F p))) :
    ∃ s : Relative.Field (U), ∀ i z, z ∈ (K i) →
      s.val i =ᶠ[𝓝 (x, z)] f i ∘ (L i) := by
  have aux (i : Fin S.size) : ∃ g : Model d × ℂ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ z ∈ (K i), g =ᶠ[𝓝 (x, z)] f i ∘ (L i) := by
    have hc := (isCompact_singleton (x := x)).prod (isCompact_closedBall (0 : ℂ) (S.disk i).r)
    obtain ⟨g, hg, _, heq⟩ := Relative.local_extension hc (f i ∘ (L i)) (by
      rintro ⟨w, z⟩ ⟨hw, hz⟩
      change w = x at hw
      subst w
      exact hf i z hz)
    exact ⟨g, hg, fun z hz => heq _ ⟨rfl, hz⟩⟩
  choose g hg heq using aux
  refine ⟨⟨g, hg,?_⟩, heq⟩
  intro i j z hz
  have hd := (Motion.expand i j hz).1
  obtain ⟨ht, h⟩ := (S.disk i).moves (S.disk j) hd
  have hc := ((S.patch i).cross_overlap (S.patch j) R hx he hY hZ hd).1.continuousAt.tendsto
  rw [(S.patch i).cross_at (S.patch j) R hx he hY hZ
    (ball_subset_closedBall hd.1) (ball_subset_closedBall ht) h] at hc
  filter_upwards [heq i z (ball_subset_closedBall hd.1),
    hc.eventually (heq j _ (ball_subset_closedBall ht)), hi i j z hz] with p hu hv hp
  exact hu.trans (hp.trans hv.symm)

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
