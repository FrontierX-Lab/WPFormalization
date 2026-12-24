import Papers.WP.Proof.Tight.JointTightExtension

/-! A two-sided length budget for extensions. Simple crossing pairs require
at most four new coordinates. In the self-intersection case, the total
length of the additional boundary curves controls both window and count. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightLarge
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

open TightGeometry TightTopology WP.Tight.SpectrumTupleExtensions

variable {g n r : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "C₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X

open TightExtension

def Frontier (Γ : Fin r → C₀) (L : ℝ) : Prop :=
  ∃ (m : ℕ) (Δ : Fin (r + m) → C₀), geodesics.GoodTuple Δ ∧ topology.Separating Δ ∧
    (∀ i : Fin r, Δ (Fin.castAdd m i) = Γ i) ∧
    (∑ i : Fin m, geodesics.length (Δ (i.natAdd r))) ≤ L

def Nonsimple (Γ : Fin r → C₀) (b : ℝ) : Prop :=
  ∀ γ : C₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.length γ ≤ b →
    ¬geodesics.simple γ → Frontier X Γ (2 * b * ((r : ℝ) + 2))

def Outcome (Γ : Fin r → C₀) (s ε B : ℝ) : Prop :=
  ∃ m : ℕ, (m : ℝ) ≤ 2 * B * ((r : ℝ) + 2) / ε ∧
    Extras X Γ m (s * (2 * B * ((r : ℝ) + 2)))

theorem bound (s ε B : ℝ) (hs : 0 < s) (hε : 0 < ε) (hB : 0 < B)
    (Γ : Fin r → C₀) (hΓ : ∀ i, geodesics.length (Γ i) ≤ s * B)
    (hshort : ∀ γ : C₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ →
      s * ε < geodesics.length γ)
    (h : Frontier X Γ (2 * (s * B) * ((r : ℝ) + 2))) :
    Outcome X Γ s ε B := by
  obtain ⟨m, Δ, hΔ, hsep, hpre, hl⟩ := h
  let ℓ := fun i : Fin m => geodesics.length (Δ (i.natAdd r))
  have hmin (i : Fin m) : s * ε ≤ ℓ i := by
    obtain ⟨hp, ht, hc, _⟩ := hΔ.2.1 (i.natAdd r)
    exact (hshort _ hp ht hc).le
  have hbound : (m : ℝ) * (s * ε) ≤ 2 * (s * B) * ((r : ℝ) + 2) := by
    refine le_trans ?_ hl
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmin i)
  refine ⟨m, ?_, Δ, hΔ, hsep, hpre, ?_⟩
  · apply (le_div_iff₀ hε).mpr
    apply le_of_mul_le_mul_left _ hs
    linarith
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro t
    rw [hpre]
    refine (hΓ t).trans ?_
    have hp : 0 ≤ s * B * r := by positivity
    have hq : 0 ≤ s * B := by positivity
    linarith
  intro t
  have hsum : ℓ t ≤ ∑ i, ℓ i :=
    Finset.single_le_sum (fun i _ => (mul_pos hs hε).le.trans (hmin i)) (Finset.mem_univ t)
  exact (hsum.trans hl).trans_eq (by ring)

theorem two (s ε B : ℝ) (hs : 0 < s) (hε : 0 < ε) (hB : 0 < B)
    (Γ : Fin r → C₀) (h : ∃ m : ℕ, m ≤ 4 ∧ Extras X Γ m (4 * (s * B)))
    (hgap : s * ε < s * B) : Outcome X Γ s ε B := by
  obtain ⟨m, hm, Δ, hΔ, hsep, hpre, hl⟩ := h
  have hab := (mul_lt_mul_iff_right₀ hs).mp hgap
  have hn : 0 ≤ B * r := by positivity
  refine ⟨m, ?_, Δ, hΔ, hsep, hpre, fun i => (hl i).trans ?_⟩
  · apply (le_div_iff₀ hε).mpr
    have hb : (m : ℝ) ≤ 4 := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_right hb hε.le]
  have hp := mul_nonneg hs.le hn
  linarith

theorem extend_no_short_expanded (ha : Arc X) (hg : 2 ≤ g)
    (s ε B : ℝ) (hs : 0 < s) (hε : 0 < ε) (hB : 0 < B)
    (ht : geodesics.NoSimpleLengthTies (X := X))
    (Γ : Fin r → C₀) (h : geodesics.GoodTuple Γ)
    (hΓ : ∀ i, geodesics.length (Γ i) ≤ s * B)
    (hshort : ∀ γ : C₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ →
      s * ε < geodesics.length γ)
    (hns : Nonsimple X Γ (s * B)) (hbad : BadConfiguration geodesics X (s * B)) :
    Outcome X Γ s ε B := by
  have h₁ := bound X s ε B hs hε hB Γ hΓ hshort
  rcases hbad with ⟨γ, hp, hu, hl, hc⟩ | ⟨γ, δ, hn, hp, hp', hu, hu', hl, hl', hd⟩
  · exact h₁ (hns γ hp hu hl hc)
  by_cases hc : geodesics.simple γ
  · by_cases hc' : geodesics.simple δ
    · exact two X s ε B hs hε hB Γ
        (pair X ha hg ht (s * B) Γ h hΓ γ δ hn hp hp' hu hu' hc hc' hl hl' hd)
        ((hshort γ hp hu hc).trans_le hl)
    exact h₁ (hns δ hp' hu' hl' hc')
  exact h₁ (hns γ hp hu hl hc)

end WP.V5.GenuineChildCut.TightLarge
end
