import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarExcursions.DeckTrace
import Papers.WP.Proof.Critical.ShortConfigurationRecordingIntersections

/-! Actual simple-axis translate separation on the source deck-isometry
group. The source period and simple trace themselves identify every crossing
deck element as a power; no global SL group or peripheral segment bound occurs. -/
noncomputable section
universe u v g x
namespace WP.V5.Stage1.CollarLifted
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set

lemma group_pow_axis {G : Type g} {X : Type x} [Group G] [MulAction G X]
    (δ : G) (a : ℝ → X) (T : ℝ) (htrans : ∀ t, δ • a t = a (t+T))
    (n : ℕ) (t : ℝ) : δ^n • a t = a (t+(n : ℝ)*T) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,ih,htrans]
    congr 1
    push_cast
    ring

lemma group_zpow_axis {G : Type g} {X : Type x} [Group G] [MulAction G X]
    (δ : G) (a : ℝ → X) (T : ℝ) (htrans : ∀ t, δ • a t = a (t+T))
    (n : ℤ) (t : ℝ) : δ^n • a t = a (t+(n : ℝ)*T) := by
  have hinv (t : ℝ) : δ⁻¹ • a t = a (t+(-T)) := by
    apply MulAction.injective δ
    change δ • (δ⁻¹ • a t) = δ • a (t+(-T))
    rw [smul_inv_smul,htrans]
    congr 1
    ring
  cases n with
  | ofNat n => simpa using group_pow_axis δ a T htrans n t
  | negSucc n =>
    have h := group_pow_axis δ⁻¹ a (-T) hinv (n+1) t
    simpa only [zpow_negSucc,inv_pow,Int.cast_negSucc,Nat.cast_add,Nat.cast_one,
      neg_mul,mul_neg] using h

lemma simple_parameter_eq_shift (B : BorderedGeometry.{u,v}) (α : B.curves.Primitive)
    (hsimple : SimpleTrace B α) (s t : ℝ) (he : curveParam B α s = curveParam B α t) :
    ∃ n : ℤ, s = t+(n : ℝ)*B.curves.length α := by
  have hp := (B.curves.representative α).period_pos
  have hperiod := WP.Critical.ShortConfiguration.curveParam_periodic B α
  have hs : curveParam B α (toIcoMod hp 0 s) = curveParam B α s :=
    hperiod.sub_zsmul_eq (toIcoDiv hp 0 s)
  have ht : curveParam B α (toIcoMod hp 0 t) = curveParam B α t :=
    hperiod.sub_zsmul_eq (toIcoDiv hp 0 t)
  have hmods := hsimple (toIcoMod_mem_Ico' hp s) (toIcoMod_mem_Ico' hp t)
    (hs.trans (he.trans ht.symm))
  obtain ⟨n,hn⟩ := (toIcoMod_eq_toIcoMod hp (a := 0) (b := t) (c := s)).mp hmods.symm
  rw [zsmul_eq_mul] at hn
  refine ⟨n,?_⟩
  change s = t+(n : ℝ)*(B.curves.representative α).period
  linarith

/-- Intersecting translates of the original simple primitive axis differ
by an integer power of its original physical deck period. -/
theorem actual_simple_axis_intersection_deck_power (B : BorderedGeometry.{u,v})
    (α : B.curves.Primitive) (hsimple : SimpleTrace B α) (δ : B.surface.Γ)
    (s t : ℝ) (he : δ.val ((B.curves.representative α).axis t) =
      (B.curves.representative α).axis s) :
    ∃ n : ℤ, δ = (B.curves.representative α).deck^n := by
  let a := (B.curves.representative α).axis
  have hproj : curveParam B α t = curveParam B α s :=
    (B.surface.fibers _ ((B.curves.representative α).in_domain t)
      _ ((B.curves.representative α).in_domain s)).mpr ⟨δ,he⟩
  obtain ⟨n,hn⟩ := simple_parameter_eq_shift B α hsimple s t hproj.symm
  let : MulAction B.surface.Γ UpperHalfPlane := {
    smul := fun δ z => δ.val z
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  let : IsCancelSMul B.surface.Γ UpperHalfPlane := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    exact B.surface.free
  refine ⟨n,?_⟩
  apply IsCancelSMul.right_cancel _ _ (a t)
  rw [group_zpow_axis (B.curves.representative α).deck a (B.curves.length α)
    (B.curves.representative α).translates n t]
  rw [←hn]
  exact he

end WP.V5.Stage1.CollarLifted
