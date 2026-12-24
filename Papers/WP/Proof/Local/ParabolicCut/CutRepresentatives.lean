import Papers.WP.Proof.Local.ParabolicCut.CompactGap
import Papers.WP.Proof.Local.CutTree.Components
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Mathlib.Algebra.Order.ToIntervalMod

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.ParabolicCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

theorem psl_zpow_smul_axis (g : PSL2) (a : ℝ → ℍ) (P : ℝ)
    (ht : ∀ t, g • a t = a (t + P)) (n : ℤ) (t : ℝ) :
    g ^ n • a t = a (t + n * P) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  change ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) A) ^ n • a t = a (t + n * P)
  rw [← map_zpow (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) A n]
  change (A ^ n) • a t = a (t + n * P)
  exact WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots.zpow_smul_axis A a P ht n t

def cutRepresentatives : Set ℍ := ⋃ i, (cut i).axis '' Icc 0 (cut i).period

theorem cutRepresentatives_compact : IsCompact (cutRepresentatives Gamma cut) := by
  exact isCompact_iUnion (fun i => isCompact_Icc.image (cut i).isometry.continuous)

/-- A representative is an actual physical axis point in one actual period
segment, and the transporter belongs to the SAME actual deck group. -/
theorem cut_point_representative (z : ℍ)
    (hz : z ∈ projection Gamma ⁻¹' downstairsCut Gamma cut) :
    ∃ w ∈ cutRepresentatives Gamma cut, ∃ g : Deck Gamma, (g : PSL2) • w = z := by
  obtain ⟨i, q, ⟨t, rfl⟩, hp⟩ := mem_iUnion.mp hz
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico (cut i).period_pos t 0
  let r : ℝ := t - n • (cut i).period
  have hr : r ∈ Icc 0 (cut i).period := ⟨hn.1, by change t - n • (cut i).period ≤ (cut i).period; linarith [hn.2]⟩
  obtain ⟨b, hb⟩ := (projection_eq_iff Gamma ((cut i).axis t) z).1 hp
  refine ⟨(cut i).axis r, mem_iUnion.mpr ⟨i, r, hr, rfl⟩,
    b * (cut i).deck ^ n, ?_⟩
  change ((b : PSL2) * ((cut i).deck : PSL2) ^ n) • (cut i).axis r = z
  rw [mul_smul, psl_zpow_smul_axis _ _ _ (cut i).translates]
  have he : r + (n : ℝ) * (cut i).period = t := by simp [r, zsmul_eq_mul]
  rw [he]
  exact hb

/-- Compact period representatives and actual conjugation transport give one
positive gap on EVERY lift of the finite closed-geodesic cut. -/
theorem cut_uniform_gap : ∃ ε : ℝ, 0 < ε ∧
    ∀ z ∈ projection Gamma ⁻¹' downstairsCut Gamma cut,
      ∀ a : Deck Gamma, a ≠ 1 → ε ≤ dist z ((a : PSL2) • z) := by
  obtain ⟨ε, hε, hgap⟩ := compact_uniform_gap Gamma _ (cutRepresentatives_compact Gamma cut)
  refine ⟨ε, hε, ?_⟩
  intro z hz a ha
  obtain ⟨w, hw, b, hb⟩ := cut_point_representative Gamma cut z hz
  let c : Deck Gamma := b⁻¹ * a * b
  have hc : c ≠ 1 := by
    intro he
    apply ha
    have hh := congrArg (fun k : Deck Gamma => b * k * b⁻¹) he
    simpa [c, mul_assoc] using hh
  have hd : dist w ((c : PSL2) • w) = dist z ((a : PSL2) • z) := by
    rw [← (isometry_smul ℍ (b : PSL2)).dist_eq]
    simp only [c, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul, hb]
  rw [← hd]
  exact hgap w hw c hc

end WP.V5.Local.ParabolicCut
