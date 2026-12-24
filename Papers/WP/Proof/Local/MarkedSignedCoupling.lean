import Papers.WP.Proof.Local.MarkedVisitSpatial
import Papers.WP.Proof.Local.MarkedSignedSample

/-! Couple the physical signed step process to its preorder samples at all times at once. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem signedValue_near {t : FiniteTree} {N : ℕ} {r v : ℝ} (hn : 0 < N)
    (h : t ∈ visitGood N r v) (hr : 1 / (N : ℝ) ≤ r) (x : I) :
    |signedValue N t x - signedSample N t x| ≤ v + v := by
  have he := signedTime_near t x
  rw [h.1] at he
  rw [signedValue,signedSample,signedValue_label]
  exact (signedScale_contract hn _ _).trans
    (visit_near_sample h _ _ (he.trans hr))

theorem signedSample_near {t : FiniteTree} {N : ℕ} {r v : ℝ} (hn : 0 < N)
    (h : t ∈ visitGood N r v) {x y : I} (he : dist x y ≤ r) :
    |signedSample N t x - signedSample N t y| ≤ v :=
  (signedScale_contract hn _ _).trans (h.2.2 x y he)

def signedGood (N : ℕ) (r ε : ℝ) : Set FiniteTree :=
  {t | (∀ x : I, |signedValue N t x - signedSample N t x| ≤ ε) ∧
    ∀ x y : I, dist x y ≤ r → |signedValue N t x - signedValue N t y| ≤ ε}

theorem original_child_signed_modulus {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, ChildLaw.conditionedChild N (signedGood N r ε)ᶜ ≤
      ENNReal.ofReal δ := by
  obtain ⟨r,hr,h⟩ := original_child_visit_high hδ (show 0 < ε / 5 by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_gt_atTop 0,h,tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hr)] with N hn he hd
  refine le_trans (measure_mono (Set.compl_subset_compl.mpr ?_)) he
  intro t ht
  have h₁ := signedValue_near hn ht hd.le
  refine ⟨fun x => (h₁ x).trans (by linarith),?_⟩
  intro x y hx
  have h₂ := h₁ y
  rw [abs_sub_comm] at h₂
  refine (abs_sub_le _ _ _).trans ((add_le_add (h₁ x) ((abs_sub_le _ _ _).trans
    (add_le_add (signedSample_near hn ht hx) h₂))).trans ?_)
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
