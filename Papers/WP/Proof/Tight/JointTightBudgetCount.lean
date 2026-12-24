import Papers.WP.Proof.Tight.JointTightBudget

/-! Prefix-preserving surgery counts each marked input at most once.
A single bounded list of separating counts controls both branches. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped _root_.Topology ENNReal NNReal _root_.Classical
namespace WP.V5.GenuineChildCut.TightBudgetCount
open External Set MeasureTheory Filter
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.TightMoments WP.Tight WP.Tight.SpectrumTupleExtensions
open TightGeometry TightTopology TightBudget TightExtension

variable {g n r : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))

lemma scaled (l : ℝ) (hl : 0 ≤ l) : 1 ≤ (tightScale l)⁻¹ := by
  have hy := (Analysis.densityY_spec l hl).1
  have hp := Analysis.r_le_pi _ hy
  apply (one_le_inv₀ (TightConnected.tightScale_pos l hl)).mpr
  rw [tightScale,div_le_iff₀ Real.pi_pos,one_mul]
  exact (Real.sqrt_le_iff).mpr ⟨Real.pi_pos.le,by linarith [hy.1]⟩

lemma longer (B ε : ℝ) (he : 0 < ε) (h : ε ≤ B) :
    2 * (B + ε) ≤ window B ε := by
  unfold window
  linarith [show 0 < 8 / ε by positivity]

theorem pointwise (ha : Arc X) (hn : Self X) (hg : 2 ≤ g)
    (ht : geodesics.NoSimpleLengthTies (X := X))
    (s ε a B : ℝ) (hs : 1 ≤ s) (he : 0 < ε) (hea : ε < a) (haB : a ≤ B) :
    (if BadConfiguration geodesics X (s * B) then
      Nat.card {Γ : Fin r → Curve geodesics X // WindowTuple geodesics X
        (fun _ => s * a) (fun _ => s * B) Γ} else 0) ≤
    Nat.card {Δ : Fin (r+1) → Curve geodesics X // ShortAugmentedTuple geodesics X
      (fun _ => s * a) (fun _ => s * B) (s * ε) Δ} +
    ∑ m : Fin 5, Nat.card {Δ : Fin (r + m.val) → Curve geodesics X //
      SeparatingTuple geodesics topology X (r + m.val) (s * window B ε) Δ} := by
  by_cases hbad : BadConfiguration geodesics X (s * B)
  case neg => rw [ite_eq_right hbad];exact Nat.zero_le _
  rw [ite_eq_left hbad]
  let lo : Fin r → ℝ := fun _ => s * a
  let hi : Fin r → ℝ := fun _ => s * B
  let k : Option (Fin 5) → ℕ
    | none => 1
    | some j => j.val
  let R : (i : Option (Fin 5)) → (Fin (r + k i) → Curve geodesics X) → Prop := fun i =>
    match i with
    | none => ShortAugmentedTuple geodesics X lo hi (s * ε)
    | some j => SeparatingTuple geodesics topology X (r + j.val) (s * window B ε)
  let _ : ∀ i : Option (Fin 5), Finite {Δ // R i Δ} := by
    intro i
    cases i with
    | none =>
      exact finite_short_augmented_tuples geodesics X lo hi (s * ε) (s * B)
        (fun _ => le_rfl)
    | some j => exact finite_separating_tuples geodesics topology X _ _
  have hbound : Nat.card {Γ : Fin r → Curve geodesics X //
      WindowTuple geodesics X lo hi Γ} ≤
      ∑ i : Option (Fin 5), Nat.card {Δ // R i Δ} := by
    apply card_le_sum_of_prefix_extensions r k (WindowTuple geodesics X lo hi) R
    intro Γ hΓ
    have hs' := zero_lt_one.trans_le hs
    by_cases hshort : HasShortSimple geodesics X (s * ε)
    · obtain hshort'|hsep := augment_with_short_expanded X ha hg s ε a B hs' hea ht Γ
        hΓ.1 hΓ.2 hshort
      · obtain ⟨Δ,hgood,hpre,hlast⟩ := hshort'
        refine ⟨none,Δ,⟨hgood,?_,hlast⟩,hpre⟩
        intro i
        rw [hpre i]
        exact hΓ.2 i
      obtain ⟨m,hm,H⟩ := hsep
      obtain ⟨Δ,hgood,hsep,hpre,hL⟩ := grow X
        (mul_le_mul_of_nonneg_left (longer B ε he (hea.le.trans haB)) hs'.le) H
      exact ⟨some ⟨m,by omega⟩,Δ,⟨hgood,hsep,hL⟩,hpre⟩
    obtain ⟨m,hm,Δ,hgood,hsep,hpre,hL⟩ :=
      cover X ha hn hg ht s ε B hs he Γ hΓ.1 (fun i => (hΓ.2 i).2)
        (fun γ hp hu hc => lt_of_not_ge fun hl => hshort ⟨γ,hp,hu,hc,hl⟩) hbad
    exact ⟨some ⟨m,by omega⟩,Δ,⟨hgood,hsep,hL⟩,hpre⟩
  simpa only [Fintype.sum_option,R,k,lo,hi] using hbound

end WP.V5.GenuineChildCut.TightBudgetCount
end
