import Papers.WP.Proof.Local.MarkedPairUnion
import Papers.WP.Proof.Local.MarkedSpatialSupport

/-! Good words for second and twenty-fourth moments, uniformly over
all pairs of vertices. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def momentSlack (K : ℝ) (N r : ℕ) :=
  (1 + K * momentConst r) * (N : ℝ) ^ ((9:ℝ)/32)

def momentGood (K : ℝ) (N : ℕ) : Set Word :=
  usable N K (rankCeiling K N) ∩
    (badPrefix 1 (rankCeiling K N) (momentSlack K N 1))ᶜ ∩
    (badPrefix 23 (rankCeiling K N) (momentSlack K N 23))ᶜ

theorem momentGood_high (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N in atTop,
      (ChildLaw.conditionedChild N).real
        (ordinaryMarkedWordReadout ⁻¹' momentGood K N)ᶜ ≤ δ := by
  have h₀ : 0 < δ/3 := by positivity
  obtain ⟨K,hK,h⟩ := usable_prob _ h₀
  have hb := Eventually.of_forall (f := atTop) (rankCeiling_le hK.le)
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,
    (fixed_prefix_vanishes 1 K hK.le (rankCeiling K) hb).eventually (gt_mem_nhds h₀),
    (fixed_prefix_vanishes 23 K hK.le (rankCeiling K) hb).eventually (gt_mem_nhds h₀)]
    with N hu hn h₁ h₂
  have := ChildLaw.conditionedChild_probability N hn
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (measureReal_union_le _ _) le_rfl).trans
      ((add_le_add (add_le_add hu h₁.le) h₂.le).trans (by linarith))))
  simp only [momentGood,momentSlack,preimage_inter,preimage_compl,compl_inter,compl_compl]
  exact Set.Subset.rfl

theorem good_to_pairGood {K : ℝ} {N : ℕ} {w : Word} (hw : w ∈ momentGood K N)
    (B : ℝ) (i j : Word → ℕ)
    (hi : armLength w (i w) (j w) ≤ B) (hj : armLength w (j w) (i w) ≤ B) :
    w ∈ pairGood (rankCeiling K N) (momentSlack K N 1) (momentSlack K N 23) B i j := by
  obtain ⟨⟨⟨s,rfl,hs,_,hD⟩,h₁⟩,h₂⟩ := hw
  exact ⟨s,rfl,hs,h₁,h₂,hD,hi,hj⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
