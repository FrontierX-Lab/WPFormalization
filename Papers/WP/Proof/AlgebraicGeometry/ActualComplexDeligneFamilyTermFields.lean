import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermMatches

/-! Terms computing the weighted density on every smooth fibre near a fixed centre. -/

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

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}

open MeasureTheory

namespace FamilyTerm

variable (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m) (φ : ℝ → ℝ)

local notation "J" T => regular_centre T R hx he hY hZ

def Fits (W : NormalWindow k₀ j) (x : Model d) (L : FamilyTerm P j) : Prop :=
  ∀ᶠ y in 𝓝 x, ∃ h : L.Valid y,
    ∀ (hy : y ∈ (P j).coordinates.domain) (_ : Smooth (P.curve j y).prestable.projection)
      (hv : y ∈ W.domain) (T : System F (P.curve j y))
      (A : Relative.Curvature (T.familyCover R hy he hY hZ))
      (g t : Relative.Field (T.familyCover R hy he hY hZ)),
      T.Framed R hy he hY hZ m A → ReadsAt R hy he hY hZ m T hv g t φ →
      h.Matches (T.regular_centre R hy he hY hZ) ((Display.full g A t).slice y)
        (fun l z => E.weight (T.patch l).i ((T.patch l).a z))

local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)

theorem of_fields (W : NormalWindow k₀ j) (x : Model d) (i : Index Z)
    (f : Model d × ℂ → Model e) (H : Model d × ℂ → Point (base).prestable.curve)
    (r : Point (base).prestable.curve → Model d × ℂ) (a b : Model d × ℂ → ℝ)
    (h : ∀ᶠ z in 𝓝 (x, (0 : ℂ)), AnalyticAt ℂ f z ∧
      FamilyGerm (P := P) (j := j) H r z ∧ f z ∈ (Q i).coordinates.domain ∧
      ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ b z ∧
      ∀ (hz : z.1 ∈ (P j).coordinates.domain)
        (_ : Smooth (P.curve j z.1).prestable.projection) (hv : z.1 ∈ W.domain)
        (T : System F (P.curve j z.1)) (g t : Relative.Field (T.familyCover R hz he hY hZ)),
        ReadsAt R hz he hY hZ m T hv g t φ →
        ∀ l u, u ∈ closedBall (0 : ℂ) (T.disk l).r →
          H z = (T.disk l).point u ≫ pullback.fst pr ((P j).coordinates.point z.1) →
          Nonempty (Q.curve i (f z) ⟶ Q.curve (T.patch l).i ((T.patch l).a u)) ∧
          (u ≠ 0 → a z = g.val l (z.1, u) ∧ b z = t.val l (z.1, u))) :
    ∃ L : FamilyTerm P j, Fits R he hY hZ m F E φ W x L ∧ L.bump.chart = H ∧
      ∀ᶠ z in 𝓝 (x, (0 : ℂ)), L.bump.val z = 1 := by
  obtain ⟨a', ha, ha'⟩ := extend (h.mono fun _ h₁ => h₁.2.2.2.1)
  obtain ⟨b', hb, hb'⟩ := extend (h.mono fun _ h₁ => h₁.2.2.2.2.1)
  obtain ⟨u, hu, hu'⟩ := extend (f := E.weight i ∘ f) (h.mono fun z h₁ =>
    ((E.smooth i).contDiffAt ((Q i).coordinates.isOpen.mem_nhds h₁.2.2.1)).comp z
      (h₁.1.restrictScalars (𝕜 := ℝ)).contDiffAt)
  obtain ⟨v, hv, hv'⟩ := extend (f := logMetric m i ∘ f) (h.mono fun z h₁ =>
    (log_smooth m h₁.2.2.1).comp z (h₁.1.restrictScalars (𝕜 := ℝ)).contDiffAt)
  let Ω := hessian (prodJ (Hermitian.J d)) v (ver _ 1) (ver _ Complex.I)
  have hΩ : ContDiff ℝ ∞ Ω :=
    contDiff_const.mul
      ((smooth_dir (smooth_dir hv _) _).sub (smooth_dir (smooth_dir hv _) _))
  have hcomb := (h.mono fun _ h₁ => h₁.2.1).and
    (h.and (ha'.and (hb'.and (hu'.and hv'.eventuallyEq_nhds))))
  obtain ⟨L, hL, ha₁, hb₁, hu₁, hv₁, h₁, h₂⟩ := pack H r a' b' u Ω ha hb hu hΩ _ hcomb
  refine ⟨L, ?_, hL, h₁⟩
  filter_upwards [h₂] with y hy
  refine ⟨hy.1, ?_⟩
  intro hy' hs' hw T A g t hA ht
  apply hy.1.matches (i := i) f E hA g t
  intro z hz
  obtain ⟨hh, h₃, h₄, h₅, h₆⟩ := hy.2 z hz
  refine ⟨hh.1, hh.2.2.1, ?_, ?_, ?_⟩
  · rw [hu₁]
    exact h₅
  · rw [hv₁]
    exact read_as_hessian m hh.1 hh.2.2.1 hv.contDiffAt h₆ _ _
  intro l w hl hp
  rw [hL] at hp
  rw [ha₁, hb₁, h₃, h₄]
  exact hh.2.2.2.2.2 hy' hs' hw T g t ht l w hl hp

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
