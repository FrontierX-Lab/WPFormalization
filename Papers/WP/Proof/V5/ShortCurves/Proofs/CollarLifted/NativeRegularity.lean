import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.NativeDiscrete
import Papers.WP.Proof.Local.Joint.SourceSurface
import Papers.WP.Proof.Local.T0.ClassicalFuchsian

/-! The same source PSL subgroup receives actual regularity proofs. The
ordinary cyclic-centralizer theorem is an existing precisely sourced classical
leaf; no surface-specific regularity or statistic is introduced as a premise. -/
noncomputable section
universe u
open scoped UpperHalfPlane
namespace WP.V5.Stage1.CollarLifted
open WP.External.HyperbolicPacking WP.V5.Local.Joint

lemma actual_sourceDeck_free_action (S : QuotientSurface.{u}) :
    IsCancelSMul (sourceDeck S) ℍ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  exact sourceDeck_free S

/-- Ordinary torsion-freeness follows conditionally from the already registered
classical cyclic centralizer, on the exact original source group. -/
theorem actual_sourceDeck_torsionFree (S : QuotientSurface.{u}) :
    WP.V5.Local.TorsionFree (sourceDeck S) := by
  let : DiscreteTopology (sourceDeck S) := actual_sourceDeck_discrete S
  let : IsCancelSMul (sourceDeck S) ℍ := actual_sourceDeck_free_action S
  intro a m hm ham
  by_contra hne
  have hane : (a : WP.V5.Local.PSL2) ≠ 1 := by
    intro he
    exact hne (Subtype.ext he)
  obtain ⟨c,hc,hcinf,hcent⟩ := WP.V5.ClassicalFuchsian.exists_cyclic_centralizer
    (sourceDeck S) a a.property hane
  have hcyc := (hcent (a : WP.V5.Local.PSL2) a.property).mp (Commute.refl _)
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hcyc
  have hp : (c^n)^m = 1 := by
    rw [hn]
    exact congrArg Subtype.val ham
  have he : c^(n*(m : ℤ)) = c^(0 : ℤ) := by
    simpa only [zpow_mul,zpow_natCast,zpow_zero] using hp
  have hz : n*(m : ℤ) = 0 := injective_zpow_iff_not_isOfFinOrder.mpr hcinf he
  have hn0 : n=0 := (mul_eq_zero.mp hz).resolve_right (by exact_mod_cast Nat.ne_of_gt hm)
  have ha0 : (a : WP.V5.Local.PSL2) = 1 := by rw [←hn,hn0,zpow_zero]
  exact hne (Subtype.ext ha0)

/-- The old unconstructed regularity specification is now inhabited on the
same source group, with its classical centralizer dependency explicit. -/
theorem actual_sourceDeck_regularity (S : QuotientSurface.{u}) : DeckRegularity S :=
  ⟨actual_sourceDeck_discrete S,actual_sourceDeck_torsionFree S⟩

end WP.V5.Stage1.CollarLifted
