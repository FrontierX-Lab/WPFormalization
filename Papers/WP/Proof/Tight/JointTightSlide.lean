import Papers.WP.Proof.Tight.JointCuspCarry
import Papers.WP.Proof.Tight.JointCuspHits
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives
import Papers.WP.Proof.Local.T0.ClassicalFuchsian
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes

/-! Closing a simple returning arc on either side of its endpoint. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightSlide
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open WP.Geometry.HyperbolicModel.ConvexDomain

open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open CuspSecant CuspPair

theorem rigid {Γ : SurfaceGroup} (a : Deck Γ) (ha : a ≠ 1) (m : ℤ)
    (h : pslConjugateOrInverse (a ^ m) a) : m = 1 ∨ m = -1 := by
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  have hInf : ¬IsOfFinOrder a := by
    intro ht
    obtain ⟨n, hn, he⟩ := ht.exists_pow_eq_one
    exact ha (Γ.property.2 a n hn he)
  have hi := injective_zpow_iff_not_isOfFinOrder.mpr hInf
  have key (c : Deck Γ) (n : ℤ) (he : c * a * c⁻¹ = a ^ n) : n = 1 := by
    have hc : Commute a (c * a * c⁻¹) := by rw [he]; exact (Commute.refl a).zpow_right _
    have hac : Commute a c := by
      have h := WP.V5.ClassicalFuchsian.commute_of_commute_conjugate (Deck Γ)
        a c a.property (fun e => ha (Subtype.ext e)) c.property (congrArg Subtype.val hc.eq)
      exact Subtype.ext h.eq
    rw [← hac.eq, mul_inv_cancel_right] at he
    exact hi (he.symm.trans (zpow_one a).symm)
  obtain ⟨c, he | he⟩ := pslConjugateOrInverse_equivalence.symm h
  · exact Or.inl (key c m he.symm)
  have hx : c * a * c⁻¹ = a ^ (-m) := by rw [zpow_neg, he]; group
  have := key c _ hx
  omega

lemma adjacent (m : ℤ) (h : ∀ n ∈ ({m, m + 1} : Set ℤ), ¬3 ∣ n → n = 1 ∨ n = -1) :
    m = 0 ∨ m + 1 = 0 := by
  have h₀ := h m (by simp)
  have h₁ := h (m + 1) (by simp)
  omega

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : MarkedRepresentation P L)
local notation "G" => markedImage ρ
local notation "π" => projection (G)

variable (a b : ActualSimpleOriginalCurve (BorderedWP.markedImage ρ))
local notation "A" => a.val.axis
local notation "B" => b.val.axis
local notation "P₀" => b.val.period

lemma segment_between {r t : ℝ} (h : r ≠ t) (hl : |r - t| < (P₀)) :
    ∃ V : Path ((B) r) ((B) t), Injective ((π) ∘ V) ∧ range V ⊆ range (B) := by
  rcases h.lt_or_gt with hr | ht
  · obtain ⟨U, hu, hv⟩ := segment b r t hr (by linarith [neg_le_abs (r - t)])
    exact ⟨U, hu, hv.trans (image_subset_range _ _)⟩
  obtain ⟨U, hu, hv⟩ := segment b t r ht (by linarith [le_abs_self (r - t)])
  refine ⟨U.symm, ?_, ?_⟩
  · intro x y he
    exact unitInterval.symm_bijective.1 (hu (a₁ := unitInterval.symm x)
      (a₂ := unitInterval.symm y) he)
  rintro _ ⟨x, rfl⟩
  exact hv.trans (image_subset_range _ _) (mem_range_self (unitInterval.symm x))

theorem join {s t r u : ℝ} (ha : Clear a b s t) (he : (A) t = (B) r)
    (hne : r ≠ u) (hl : |r - u| < (P₀)) :
    Join ρ ((A) s) ((A) t) ((B) u) := by
  obtain ⟨U, hU, hU'⟩ := segment a s t ha.1 ha.2.1
  have h : ∃ V : Path ((A) t) ((B) u), Injective ((π) ∘ V) ∧ range V ⊆ range (B) := by
    rw [he]
    exact segment_between ρ b hne hl
  obtain ⟨W, hW, hW'⟩ := h
  refine ⟨U, W, hU, hW, ?_⟩
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨r, hr, hr'⟩ := hU' (mem_range_self x)
  change (π) (W y) = (π) (U x) at hy
  change (π) (U x) = _ ∨ (π) (U x) = _
  rw [← hr'] at hy ⊢
  rcases hr.1.eq_or_lt with h | h
  · exact Or.inl (congrArg ((π) ∘ (A)) h.symm)
  rcases hr.2.eq_or_lt with h' | h'
  · exact Or.inr (congrArg ((π) ∘ (A)) h')
  exact (ha.2.2 r ⟨h, h'⟩ ⟨_, hW' (mem_range_self y), hy⟩).elim

def closing (d : Deck (G)) (k : ℤ) := b.val.deck ^ k * d

def endpoint (x : ℝ) (k : ℤ) := x + (k : ℝ) * (P₀)

lemma close {s x : ℝ} (d : Deck (G)) (hs : (d : PSL2) • (A) s = (B) x) (k : ℤ) :
    (closing ρ b d k : PSL2) • (A) s = (B) (endpoint ρ b x k) := by
  change ((b.val.deck : PSL2) ^ k * (d : PSL2)) • (A) s = _
  rw [mul_smul, hs, ParabolicCut.psl_zpow_smul_axis _ _ _ b.val.translates]
  rfl

def Result (s t : ℝ) (d : Deck (G)) (k : ℤ) :=
  let u := (closing ρ b d k : PSL2) • (A) s
  Join ρ ((A) s) ((A) t) u ∧
    physicalLength (closing ρ b d k : PSL2) < dist ((A) s) ((A) t) + dist ((A) t) u

theorem options {s t : ℝ} (d : Deck (G)) (ha : Clear a b s t)
    (hs : (d : PSL2) • (A) s ∈ range (B)) (ht : (A) t ∈ range (B))
    (ho : (A) s ∉ range (B)) :
    ∃ k : ℤ, Result ρ a b s t d k ∧ Result ρ a b s t d (k + 1) ∧
      dist ((A) t) ((closing ρ b d k : PSL2) • (A) s) +
      dist ((A) t) ((closing ρ b d (k + 1) : PSL2) • (A) s) = (P₀) := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨r, hr⟩ := ht
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico b.val.period_pos r x
  rw [zsmul_eq_mul] at hk
  let u := endpoint ρ b x k
  let v := endpoint ρ b x (k + 1)
  have h₁ : u ≤ r := by unfold u endpoint; linarith [hk.1]
  have h₂ : r < v := by unfold v endpoint; push_cast; linarith [hk.2]
  have h₃ : v = u + (P₀) := by unfold v u endpoint; push_cast; ring
  have h₀ : u < r := h₁.lt_of_ne (by
    intro h
    have he : (π) ((A) s) = (π) ((A) t) := by
      rw [← hr, ← h, ← close ρ a b d hx.symm k]
      exact (projection_smul (G) (closing ρ b d k) _).symm
    exact ha.1.ne (CuspSecant.injective a s ⟨le_rfl, lt_add_of_pos_right _ a.val.period_pos⟩
      ⟨ha.1.le, ha.2.1⟩ he))
  have main (j : ℤ) (hn : r ≠ endpoint ρ b x j) (hl : |r - endpoint ρ b x j| < (P₀)) :
      Result ρ a b s t d j := by
    refine ⟨?_, (CuspCorner.upper _ _).trans_lt (CuspCorner.strict b.val _ _ _
      ⟨r, hr⟩ ho ⟨_, (close ρ a b d hx.symm j).symm⟩ ?_)⟩
    · rw [close ρ a b d hx.symm j]
      exact join ρ a b ha hr.symm hn hl
    rw [← hr, close ρ a b d hx.symm j]
    exact b.val.isometry.injective.ne hn
  refine ⟨k, main k h₀.ne' ?_, main (k + 1) h₂.ne ?_, ?_⟩
  · change |r - u| < _
    rw [abs_of_pos (sub_pos.mpr h₀)]
    linarith
  · change |r - v| < _
    rw [abs_of_neg (sub_neg.mpr h₂)]
    linarith
  rw [close ρ a b d hx.symm, close ρ a b d hx.symm, ← hr, b.val.isometry.dist_eq,
    b.val.isometry.dist_eq, Real.dist_eq, Real.dist_eq]
  change |r - u| + |r - v| = _
  rw [abs_of_pos (sub_pos.mpr h₀), abs_of_neg (sub_neg.mpr h₂)]
  linarith

end WP.V5.GenuineChildCut.TightSlide
end
