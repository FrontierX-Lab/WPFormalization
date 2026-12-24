import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSmoothChartLimit

/-! Compactness from approximation by smooth curves and unmarked stable reduction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter ComplexEtale.Ultra
local notation:max "pt " R:max => Spec (CommRingCat.of R)


def SmoothApproximation : Prop :=
  ∀ i : Charts hr, ∃ U : (families hr i).base.Opens, CompactSpace U.toScheme ∧
    Smooth (cartesianStableFamily (families hr i).family U.ι).prestable.projection ∧
    ∀ s : Rational (families hr i).ground, ∃ a : ℕ → Rational (families hr i).ground,
      (∀ j, (a j).val (IsLocalRing.closedPoint ℂ) ∈ U) ∧
      PointLimit (fun j => (a j).val) atTop s.val

variable {d : ℕ} (P : Pieces (families hr) d)

theorem compact_of_smooth_approximation (R : P.Pairs) (h : SmoothApproximation hr)
    (h₀ : 2 ≤ g → Valuative g 0) : CompactSpace P.Orbits := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun l _ => ?_⟩
  obtain ⟨i, a, ha⟩ := lift_ultrafilter hr P l
  obtain ⟨U, hc, hs, hu⟩ := h i
  choose b hb ht using fun x => hu (a x)
  let m := Ultrafilter.of (Pieces.refineSequence l)
  let w : P.Orbits × ℕ → Rational (families hr i).ground := Function.uncurry b
  obtain ⟨j, c, s, hc', he⟩ := smooth_chart_limit hr m (fun hg =>
    h₀ hg ↥(Ultra.finite m) (FieldOf m)) i w U (fun z => hb z.1 z.2) hs
  have heq : (P.ofAffine j ∘ c) =ᶠ[(m : Filter _)] (P.ofAffine i ∘ w) := by
    filter_upwards [he] with y hy
    obtain ⟨v, hv⟩ := P.orbit_surjective (P.ofAffine i (w y))
    have e := (P.ofAffine_eq i (w y) v).mp hv.symm
    exact ((P.ofAffine_eq j (c y) v).mpr ⟨inv hy.some ≫ e.some⟩).trans hv
  have hlim := (P.ofAffine_limit j (a := c) (s := s) hc').congr' heq
  have H := Pieces.limit_of_approximation R l (P.ofAffine i ∘ a) (P.ofAffine i ∘ w)
    (fun x => P.ofAffine_limit i (a := b x) (s := a x) (ht x)) _ hlim
  refine ⟨P.ofAffine j s, Set.mem_univ _, ?_⟩
  simpa only [Tendsto, map_id] using H.congr' ha

theorem elliptic_compact_of_smooth_approximation {r : 2 < 2 * 1 + n}
    (Q : Pieces (families r) d) (R : Q.Pairs) (h : SmoothApproximation r) :
    CompactSpace Q.Orbits :=
  compact_of_smooth_approximation r Q R h (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal
