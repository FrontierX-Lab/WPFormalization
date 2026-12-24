import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueSheets

/-! A smooth partition for the open affine image via a closed graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Lift

variable {G : Type} [Group G] {D : Set ℂ}
    {δ : G → ℂ → ℂ} {p : ℂ → ℂ} {J : G → ℂ → ℝ}
local notation "E" => ℂ × ℝ
local notation "C" => 𝓘(ℝ, E)
variable {ι : Type}

theorem open_partition {U : Set ℂ} (hu : IsOpen U)
    (V : ι → Set ℂ) (hv : ∀ i, IsOpen (V i)) (hc : U ⊆ ⋃ i, V i) :
    ∃ (j : ℂ → E) (s : Set E) (r : SmoothPartitionOfUnity ι C E s),
      (∀ y ∈ U, ContDiffAt ℝ ∞ j y ∧ j y ∈ s) ∧
      ∀ i y, j y ∈ tsupport (r i) → y ∈ V i := by
  obtain ⟨b, hb, _, hs, _⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hu isClosed_empty (empty_subset _)
  let W : Set E := {p | b p.1 * p.2 = 1}
  have hw : IsClosed W :=
    isClosed_eq ((hb.continuous.comp continuous_fst).mul continuous_snd) continuous_const
  let T (i : ι) : Set E := Prod.fst ⁻¹' V i
  have ht : W ⊆ ⋃ i, T i := by
    intro p hp
    have hn : b p.1 ≠ 0 := left_ne_zero_of_mul_eq_one hp
    have hm : p.1 ∈ U := hs ▸ (show p.1 ∈ support b from hn)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hm)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨r, hr⟩ := SmoothPartitionOfUnity.exists_isSubordinate C hw T
    (fun i => (hv i).preimage continuous_fst) ht
  refine ⟨fun y => (y, (b y)⁻¹), W, r, fun y hy => ?_, fun i y h => hr i h⟩
  have hn : b y ≠ 0 := (show y ∈ support b from hs.symm ▸ hy)
  exact ⟨contDiffAt_id.prodMk (hb.contDiffAt.inv hn), mul_inv_cancel₀ hn⟩

end Lift
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
