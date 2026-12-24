import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageBoundOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageCompactBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExciseSupport

/-! A common bound near compact sets of upper orbits lying over a marked window. -/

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

namespace Passage

variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    (i : Index Z) (j : Index Y) {x : Model d}

open Deligne Deligne.Symbol Deligne.Split.Vanishing Moving
open Fibre.System System.FrameGauge

local notation:max "pt " K₀:max => Spec (CommRingCat.of K₀)
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "C₀" => Pieces.curve P j x

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))
    {k₀ : DetFrames P} {W : NormalWindow k₀ j}

variable {B : Type} [CommRing B] (D : Symbol.Germ B (k₀ j) (P j).coordinates x)

theorem bound_on_compact (E : Excision F m) {K : Set Q.Orbits} (hK : IsCompact K)
    (hS : K ⊆ E.support)
    (hx : x ∈ (P j).coordinates.domain) (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain)
    {both : Prop} (ho : ∀ v ∈ K, both → SafeAt F j m W v x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ u ∈ K, ∀ᶠ v in 𝓝 u,
      OrbitBound F R j he hY hZ m W both c v y := by
  refine compact_bound hK (OrbitBound F R j he hY hZ m W both)
    (fun h hc => OrbitBound.mono F R j he hY hZ m h hc) ?_
  intro u hu
  obtain ⟨⟨l, y, hy⟩, rfl⟩ := Q.orbit_surjective u
  exact bound_orbit F R l j he hY hZ m D hy (E.support_regular l hy (hS hu))
    hx hW hw (ho _ hu)

theorem bound_excised [CompactSpace Q.Orbits]
    (hf : ∀ l y (hy : y ∈ (Q l).coordinates.domain),
      Q.orbit ⟨l, y, hy⟩ ∈ F.nodeLocus → ∀ᶠ w in 𝓝 y, F.FibreFlat m l w)
    (hx : x ∈ (P j).coordinates.domain) (hW : Evaluation.Realizes D W) (hw : x ∈ W.domain) :
    ∃ (E : Excision F m) (U : Set Q.Orbits) (c : ℝ), 0 < c ∧
      (∀ i y (hy : y ∈ (Q i).coordinates.domain),
        y ∈ E.K i ↔ Q.orbit ⟨i, y, hy⟩ ∈ closure U) ∧
      ∀ᶠ z in 𝓝 x, (∀ hz : z ∈ W.domain, E.Clears hz) ∧
        (∀ u ∈ E.support, ∀ᶠ v in 𝓝 u, OrbitBound F R j he hY hZ m W False c v z) ∧
        (∀ u ∈ E.support ∩ closure U, ∀ᶠ v in 𝓝 u,
          OrbitBound F R j he hY hZ m W True c v z) := by
  obtain ⟨E, U, V₁, _, _, _, hU, hk, hs, he'⟩ := excise_strong F R j m hf hx hW hw
  obtain ⟨c, hc, hb⟩ := bound_on_compact F R j he hY hZ m D E E.support_compact
    Set.Subset.rfl hx hW hw (both := False) (fun _ _ h => h.elim)
  obtain ⟨c', _, hb'⟩ := bound_on_compact F R j he hY hZ m D E
    (E.support_compact.inter_right (isClosed_closure (s := U))) Set.inter_subset_left
    hx hW hw (both := True) (fun u hu _ => hs.self_of_nhds u (hU hu.2))
  refine ⟨E, U, max c c', lt_max_of_lt_left hc, hk, ?_⟩
  filter_upwards [he', hb, hb'] with z hz hg hg'
  refine ⟨hz, ?_, ?_⟩
  · intro u hu
    exact (hg u hu).mono fun _ h => OrbitBound.mono F R j he hY hZ m h (le_max_left _ _)
  intro u hu
  exact (hg' u hu).mono fun _ h => OrbitBound.mono F R j he hY hZ m h (le_max_right _ _)

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
