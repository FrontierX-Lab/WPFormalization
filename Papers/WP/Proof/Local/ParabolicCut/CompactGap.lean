import Papers.WP.Proof.Local.BallBorel.WindowFiniteness
import Papers.WP.Proof.Local.UniformPrimitive.CanonicalBridge

/-! Uniform positive displacement on an actual compact set. This ports the
existing genuine SL proper/free argument to effective PSL, without a global
SL lift and without any Margulis or count assumption. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.ParabolicCut
open WP.V5.Local WP.V5.Local.Representation
variable (Gamma : SurfaceGroup)
local instance : DiscreteTopology (Deck Gamma) := Gamma.property.1
local instance : IsCancelSMul (Deck Gamma) ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2

theorem finite_movers (R : ℝ) :
    {g : Deck Gamma | dist UpperHalfPlane.I ((g : PSL2) • UpperHalfPlane.I) ≤ R}.Finite := by
  have hh := (BallBorel.finite_group_inter_window Gamma.val.group R).preimage
    (f := fun g : Deck Gamma => (g : PSL2)) Subtype.val_injective.injOn
  exact hh.subset (fun g hg => ⟨g.property, hg⟩)

theorem compact_uniform_gap (K : Set ℍ) (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ g : Deck Gamma, g ≠ 1 →
      ε ≤ dist z ((g : PSL2) • z) := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 UpperHalfPlane.I
  let S : Set (Deck Gamma) := {g | dist UpperHalfPlane.I ((g : PSL2) • UpperHalfPlane.I) ≤ 2*R+1 ∧ g ≠ 1}
  have hS : S.Finite := (finite_movers Gamma (2*R+1)).subset (fun _ hg => hg.1)
  have hprod : IsCompact (K ×ˢ S) := hK.prod hS.isCompact
  have hd : Continuous (fun p : ℍ × Deck Gamma => dist p.1 ((p.2 : PSL2) • p.1)) := by fun_prop
  obtain ⟨a, ha, hmin⟩ := hprod.exists_forall_le' hd.continuousOn (a := 0) (by
    rintro ⟨z, g⟩ ⟨_, hg⟩
    exact dist_pos.mpr (fun he => hg.2 (IsCancelSMul.eq_one_of_smul he.symm)))
  refine ⟨min a 1, lt_min ha (by norm_num), ?_⟩
  intro z hz g hg
  by_cases hsmall : dist z ((g : PSL2) • z) ≤ 1
  · have hzR : dist z UpperHalfPlane.I ≤ R := hKR hz
    have htri : dist UpperHalfPlane.I ((g : PSL2) • UpperHalfPlane.I) ≤ 2*R+1 := by
      calc
        _ ≤ dist UpperHalfPlane.I z + dist z ((g : PSL2) • z) +
            dist ((g : PSL2) • z) ((g : PSL2) • UpperHalfPlane.I) := dist_triangle4 _ _ _ _
        _ = 2 * dist z UpperHalfPlane.I + dist z ((g : PSL2) • z) := by
          rw [(isometry_smul ℍ (g : PSL2)).dist_eq, dist_comm UpperHalfPlane.I z]
          ring
        _ ≤ _ := by linarith
    exact (min_le_left a 1).trans (hmin (z, g) ⟨hz, htri, hg⟩)
  · exact (min_le_right a 1).trans (lt_of_not_ge hsmall).le

end WP.V5.Local.ParabolicCut
