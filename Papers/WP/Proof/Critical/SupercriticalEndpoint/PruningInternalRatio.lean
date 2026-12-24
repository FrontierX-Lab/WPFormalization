import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeExclusion

/-! The cut exclusion in Q.2 gives the lower bound on the internal
length-to-smaller-area infimum, including the empty cut family. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open scoped BigOperators ENNReal

universe u v

/-- Internal common-boundary cut ratios with areas in the intrinsic model.
The extended-real infimum of the empty family is infinity. -/
def internalCommonBoundaryInfimum {B : BorderedGeometry.{u, v}}
    (Q : IntrinsicPiece B) : ℝ≥0∞ :=
  sInf {t | ∃ (m : ℕ) (_ : 0 < m) (β : Fin m → Q.model.curves.Primitive),
    (∀ e, SimpleTrace Q.model (β e)) ∧
    (∀ e j, e ≠ j → Disjoint (Q.model.curves.trace (β e)) (Q.model.curves.trace (β j))) ∧
    (∀ e, Q.model.curves.trace (β e) ⊆ intrinsicInterior Q.model) ∧
    Nat.card (ConnectedComponents (internalPruningComplement Q β)) = 2 ∧
    (∀ e c, Q.model.curves.trace (β e) ⊆ frontier (internalPruningSide Q β c)) ∧
    t = ENNReal.ofReal (∑ e, Q.model.curves.length (β e)) /
      ⨅ c : ConnectedComponents (internalPruningComplement Q β),
        Q.model.surface.area (internalPruningSide Q β c)}

theorem ofReal_le_internalCommonBoundaryInfimum {B : BorderedGeometry.{u, v}}
    (Q : IntrinsicPiece B) {a : ℝ} (ha : 0 ≤ a)
    (hcut : ExcludesSmallInternalCommonBoundary Q a) :
    ENNReal.ofReal a ≤ internalCommonBoundaryInfimum Q := by
  apply le_sInf
  rintro _ ⟨m, hm, β, hs, hd, hint, htwo, hfront, rfl⟩
  let size := fun c : ConnectedComponents (internalPruningComplement Q β) =>
    Q.model.surface.area (internalPruningSide Q β c)
  let L := ∑ e, Q.model.curves.length (β e)
  have hfinite (c) : size c ≠ ∞ := by
    apply ne_of_lt
    calc
      size c ≤ Q.model.surface.area univ := MeasureTheory.measure_mono (subset_univ _)
      _ < ∞ := by rw [Q.model.gauss_bonnet]; exact ENNReal.ofReal_lt_top
  have hInf : (⨅ c, size c) ≠ ∞ := by
    have hN : Nonempty (ConnectedComponents (internalPruningComplement Q β)) :=
      (Nat.card_ne_zero.mp (by rw [htwo]; decide)).1
    obtain ⟨c⟩ := hN
    exact ne_of_lt ((iInf_le size c).trans_lt (lt_top_iff_ne_top.mpr (hfinite c)))
  have hL : 0 ≤ L :=
    Finset.sum_nonneg fun e _ => (Q.model.curves.representative (β e)).period_pos.le
  by_contra! h
  have hmul : ENNReal.ofReal L ≤ ENNReal.ofReal a * ⨅ c, size c :=
    (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.ofReal_ne_top) (Or.inl hInf)).mp h.le
  apply hcut m hm β hs hd hint htwo hfront
  intro c
  have hmon : ENNReal.ofReal a * (⨅ d, size d) ≤ ENNReal.ofReal a * size c := by
    gcongr
    exact iInf_le size c
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfinite c)) (hmul.trans hmon)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL, ENNReal.toReal_ofReal ha] using hreal

/-- An area bound and individual lower length bounds imply the threshold
needed for the internal-cut infimum of a nonroot piece in Q.2. -/
theorem ofReal_le_internalCommonBoundaryInfimum_of_area_and_length
    {B : BorderedGeometry.{u, v}} (Q : IntrinsicPiece B) {u₀ K δ : ℝ}
    (hu : 0 ≤ u₀) (hK : 0 ≤ K) (hsmall : u₀ * (2 * Real.pi * K) ≤ δ)
    (harea : Q.model.surface.area univ ≤ ENNReal.ofReal (2 * Real.pi * K))
    (hshort : ∀ γ, SimpleTrace Q.model γ →
      Q.model.curves.trace γ ⊆ intrinsicInterior Q.model → δ < Q.model.curves.length γ) :
    ENNReal.ofReal u₀ ≤ internalCommonBoundaryInfimum Q := by
  apply ofReal_le_internalCommonBoundaryInfimum Q hu
  intro m hm β hsimple _ hint htwo _ hlength
  let e : Fin m := ⟨0, hm⟩
  have hlength₀ : δ < Q.model.curves.length (β e) := hshort (β e) (hsimple e) (hint e)
  have hsum : Q.model.curves.length (β e) ≤ ∑ e, Q.model.curves.length (β e) :=
    Finset.single_le_sum
      (fun j _ => (Q.model.curves.representative (β j)).period_pos.le) (Finset.mem_univ e)
  have hN : Nonempty (ConnectedComponents (internalPruningComplement Q β)) :=
    (Nat.card_ne_zero.mp (by rw [htwo]; decide)).1
  obtain ⟨c⟩ := hN
  have hsize := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((MeasureTheory.measure_mono (subset_univ (internalPruningSide Q β c))).trans harea)
  rw [ENNReal.toReal_ofReal (by positivity)] at hsize
  exact (hlength₀.trans_le (hsum.trans ((hlength c).trans
    (mul_le_mul_of_nonneg_left hsize hu)))).not_ge hsmall

end WP.V5.EndpointCuts
