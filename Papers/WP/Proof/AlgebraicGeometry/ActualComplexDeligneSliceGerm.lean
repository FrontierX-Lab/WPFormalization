import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskIsomorphicCurvature

/-! Vertical curvature on a fixed nearby fibre in coordinates from two centres. -/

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

theorem compact_germ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {s : Set Y} (hc : IsCompact s) {p : X × Y → Prop}
    (h : ∀ z ∈ s, ∀ᶠ q in 𝓝 (x, z), p q) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ s, ∀ᶠ q in 𝓝 (y, z), p q := by
  have hi : ({x} : Set X) ×ˢ s ⊆ interior {q | p q} := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    change y = x at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨a,b,ha,_,hx,hb,hn⟩ := generalized_tube_lemma isCompact_singleton hc isOpen_interior hi
  filter_upwards [ha.eventually_mem (hx (Set.mem_singleton x))] with y hy
  intro z hz
  exact mem_interior_iff_mem_nhds.mp (hn ⟨hy,hb hz⟩)

theorem Framed.slice_germ {A : Relative.Curvature (U)}
    (ha : S.Framed R hx he hY hZ m A) :
    ∀ᶠ y in 𝓝 x, ∀ i z, z ∈ closedBall (0 : ℂ) (S.disk i).r →
      AnalyticAt ℂ (L i) (y,z) ∧
      (∀ᶠ p in 𝓝 (y,z), Patch.observes (j := j) F (S.patch i).i ((L i) p) p.1 ((H i) p)) ∧
      ∀ u v, coefficients (A.form i) u v (y,z) = readMetric m (S.patch i).i (L i) (y,z) u v := by
  obtain ⟨f,hf,hg,heq⟩ := ha
  apply eventually_all.mpr
  intro i
  let b (p : Model d × ℂ) :=
    AnalyticAt ℂ (L i) p ∧
    Patch.observes (j := j) F (S.patch i).i ((L i) p) p.1 ((H i) p) ∧
    f i p = (logMetric m (S.patch i).i ∘ (L i)) p
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (S.disk i).r) : ∀ᶠ p in 𝓝 (x,z), b p := by
    filter_upwards [((S.patch i).sheet_near R hx he hY hZ hz).1.eventually_analyticAt,
      (S.patch i).observes_near R hx he hY hZ hz,hg i z hz] with p hp ho he'
    exact ⟨hp,ho,he'⟩
  filter_upwards [compact_germ (isCompact_closedBall _ _) hb] with y hy
  intro z hz
  have h := hy z hz
  obtain ⟨hd,hi,_⟩ := h.self_of_nhds
  refine ⟨hd,h.mono fun _ hh => hh.2.1,?_⟩
  intro u v
  rw [heq]
  exact read_as_hessian m hd hi.choose (hf i).contDiffAt (h.mono fun _ hh => hh.2.2) u v

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
