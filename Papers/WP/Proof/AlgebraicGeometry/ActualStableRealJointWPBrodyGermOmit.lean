import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodySmoothLimit

/-! Hurwitz for a local germ of plots, with no global variation assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

theorem germ_omit [L.NeBot] (h : ∀ᶠ w in 𝓝 z, Plot a w ∧
    Converges (fun t : I × ℂ => F t.1 t.2) (L ×ˢ 𝓝 w) (a w) ∧
    ∀ᶠ t in L ×ˢ 𝓝 w, Plot (F t.1) t.2 ∧ P (F t.1 t.2))
    (r : W ⟶ X) [IsOpenImmersion r] (b : ℂ → Point W)
    (he : ∀ᶠ w in 𝓝 z, b w ≫ r = a w) (u : Point W → ℂ) (hz : u (b z) = 0)
    (hu : ∀ᶠ y in around (b z), Tendsto u (around y) (𝓝 (u y)) ∧
      (∀ d : ℂ → Point W, ∀ v, d v = y → AnalyticPoints d v → AnalyticAt ℂ (u ∘ d) v) ∧
      (P (y ≫ r) → u y ≠ 0)) :
    ∀ᶠ w in 𝓝 z, u (b w) = 0 := by
  obtain ⟨B,hB,hB'⟩ := h.self_of_nhds.2.1.lift r he.self_of_nhds
  have hb : Tendsto b (𝓝 z) (around (b z)) := tendsto_around.mpr fun s =>
    ((h.self_of_nhds.1.restrict_chart r b he).self_of_nhds s).continuousAt
  obtain ⟨s,hs,t,ht,he'⟩ := eventually_prod_iff.mp
    ((hB'.and h.self_of_nhds.2.2).and ((tendsto_around.mpr hB).eventually hu))
  obtain ⟨U,hU,ho,hz'⟩ := _root_.mem_nhds_iff.mp
    (ht.and (he.and ((hb.eventually hu).and h)))
  let G (i : I) (w : ℂ) := u (B (i,w))
  refine avoid_zero (F := G) (f := u ∘ b) (L := L) ho ?_ ?_ hz' hz
  · intro w hw
    have hy := hU hw
    have hc : Converges (fun p : I × ℂ => F p.1 p.2) (L ×ˢ 𝓝 w) (b w ≫ r) :=
      hy.2.1.symm ▸ hy.2.2.2.2.1
    have hd : PointLimit B (L ×ˢ 𝓝 w) (b w) := by
      apply hc.read_mono r
      filter_upwards [tendsto_fst.eventually hs,
        tendsto_snd.eventually (ho.eventually_mem hw)] with p hi hj
      exact (he' hi (hU hj).1).1.1
    exact hy.2.2.1.1.comp (tendsto_around.mpr hd)
  · filter_upwards [hs] with i hi
    have he₁ (w : ℂ) (hw : w ∈ U) := he' hi (hU hw).1
    constructor
    · intro w hw
      have hv := he₁ w hw
      have hx : AnalyticPoints (fun v => B (i,v)) w :=
        hv.1.2.1.restrict_chart r _ ((ho.eventually_mem hw).mono fun v hv' =>
          (he₁ v hv').1.1)
      exact (hv.2.2.1 _ w rfl hx).differentiableAt.differentiableWithinAt
    · intro w hw
      have hv := he₁ w hw
      exact hv.2.2.2 (hv.1.1.symm ▸ hv.1.2.2)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
