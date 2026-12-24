import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyPanels

/-! Recentring holomorphic disks in a degenerating proper family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

variable {I : Type} {W X Y : Scheme.{0}}
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {U : Set ℂ}

namespace Panels

variable (A : Panels X) (f : X ⟶ Y) [IsAffine Y] [IsProper f]
    (q : Y ⟶ k₀) [LocallyOfFiniteType q]
local notation "p" => f ≫ q

theorem tube_bounds {a : I → Point Y} {v : Point Y} {L : Filter I} (h : PointLimit a L v) :
    ∃ B : ℝ, ∀ᶠ i in L, ∀ t : Rational (p), t.val ≫ f = a i →
      ∃ j, t.val ∈ A.region (p) j B := by
  have h₀ : PointLimit (fun u : I × ℝ => a u.1) (L ×ˢ atTop) v :=
    fun r => (h r).comp tendsto_fst
  have hb : ∀ᶠ u in L ×ˢ (atTop : Filter ℝ), ∀ t : Rational (p),
      t.val ≫ f = a u.1 → ∃ j, t.val ∈ A.region (p) j u.2 := by
    apply Ultra.tube f q _ h₀ (fun u t => ∃ j, t ∈ A.region (p) j u.2)
    intro t _
    obtain ⟨j,y,hy⟩ := A.covers t.val
    refine ⟨A.dom j,inferInstance,A.incl j,inferInstance,y,hy,?_⟩
    intro l hl c hc _
    have hB : Tendsto Prod.snd l atTop := tendsto_snd.mono_left hl
    have hr : ∀ᶠ u in l, bounded (A.incl j ≫ f ≫ q) u.2 (c u).val := by
      unfold bounded
      apply (eventually_all_finset _).mpr
      intro r _
      let C := ‖complexPointEval y r‖ + 1
      have hC : ‖complexPointEval y r‖ < C := by unfold C; linarith
      filter_upwards [(hc r).norm.eventually (gt_mem_nhds hC),hB.eventually
        (eventually_ge_atTop C)] with u hu hu'
      exact lt_of_lt_of_le hu hu'
    exact hr.mono fun u hu => ⟨j,(c u).val,rfl,hu⟩
  obtain ⟨c,hc,b,hb,h⟩ := eventually_prod_iff.mp hb
  obtain ⟨B,hB⟩ := hb.exists
  exact ⟨B,hc.mono fun _ hi => h hi hB⟩

end Panels

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
