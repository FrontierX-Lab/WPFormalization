import Papers.WP.Proof.Tight.JointTightTopology

/-! A disjoint marked prefix and a simple crossing pair reduce to one
returning or joining arc. No choice of extension forgets a prefix entry.
Here each side of an arc is counted in the boundary length budget. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightExtension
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

def Arc : Prop :=
  ∀ {r : ℕ}, 2 ≤ g → geodesics.NoSimpleLengthTies (X := X) →
    ∀ (b : ℝ) (Γ : Fin r → C₀), geodesics.GoodTuple Γ →
    (∀ i, geodesics.length (Γ i) ≤ b) → ∀ γ : C₀,
    geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ → γ ∉ Set.range Γ →
    (∃ i, ¬geodesics.disjoint γ (Γ i)) →
    ∃ m : ℕ, m ≤ 3 ∧ ∃ Δ : Fin (r + m) → C₀,
      geodesics.GoodTuple Δ ∧ topology.Separating Δ ∧
      (∀ i : Fin r, Δ (Fin.castAdd m i) = Γ i) ∧
      ∀ i, geodesics.length (Δ i) ≤ 2 * (b + geodesics.length γ)

def Extras (Γ : Fin r → C₀) (m : ℕ) (L : ℝ) : Prop :=
  ∃ Δ : Fin (r + m) → C₀, geodesics.GoodTuple Δ ∧ topology.Separating Δ ∧
    (∀ i : Fin r, Δ (Fin.castAdd m i) = Γ i) ∧ ∀ i, geodesics.length (Δ i) ≤ L

theorem symmetric (γ δ : C₀) (h : geodesics.disjoint γ δ) : geodesics.disjoint δ γ :=
  ⟨h.1.symm, h.2.symm⟩

theorem outside (Γ : Fin r → C₀) (h : geodesics.GoodTuple Γ) (γ : C₀)
    (i : Fin r) (hne : γ ≠ Γ i) (hi : ¬geodesics.disjoint γ (Γ i)) :
    γ ∉ Set.range Γ := by
  rintro ⟨j, rfl⟩
  exact hi (h.2.2 j i (fun e => hne (congrArg Γ e)))

theorem append (Γ : Fin r → C₀) (h : geodesics.GoodTuple Γ) (γ : C₀)
    (hp : geodesics.primitive γ) (ht : geodesics.IsTight γ) (hs : geodesics.simple γ)
    (ho : γ ∉ Set.range Γ) (hd : ∀ i, geodesics.disjoint γ (Γ i)) :
    geodesics.GoodTuple (Fin.snoc Γ γ : Fin (r + 1) → C₀) := by
  let Δ : Fin (r + 1) → C₀ := Fin.snoc Γ γ
  have he (i : Fin r) : Δ i.castSucc = Γ i := Fin.snoc_castSucc _ _ _
  have hf : Δ (Fin.last r) = γ := Fin.snoc_last _ _
  change geodesics.GoodTuple Δ
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · intro _
      rfl
    · rename_i j
      rw [hf, he]
      exact fun e => (ho ⟨j, e.symm⟩).elim
    · rename_i i
      rw [he, hf]
      exact fun e => (ho ⟨i, e⟩).elim
    rw [he, he]
    exact fun e => congrArg Fin.castSucc (h.1 e)
  · intro i
    induction i using Fin.lastCases
    · rw [hf]
      exact ⟨hp, ht, hs, ht.1, fun b => Fin.elim0 b⟩
    rw [he]
    exact h.2.1 _
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact fun hne => (hne rfl).elim
  · rw [hf, he]
    exact fun _ => hd _
  · rw [he, hf]
    exact fun _ => symmetric X _ _ (hd _)
  rw [he, he]
  exact fun hne => h.2.2 _ _ (fun e => hne (congrArg Fin.castSucc e))

theorem augment_with_short_expanded (ha : Arc X) (hg : 2 ≤ g)
    (s ε a B : ℝ) (hs : 0 < s) (hea : ε < a)
    (ht : geodesics.NoSimpleLengthTies (X := X))
    (Γ : Fin r → C₀) (h : geodesics.GoodTuple Γ)
    (hΓ : ∀ i, s * a ≤ geodesics.length (Γ i) ∧ geodesics.length (Γ i) ≤ s * B)
    (hshort : HasShortSimple geodesics X (s * ε)) :
    (∃ Δ : Fin (r + 1) → C₀, geodesics.GoodTuple Δ ∧
      (∀ i : Fin r, Δ (Fin.castAdd 1 i) = Γ i) ∧ geodesics.length (Δ (Fin.last r)) ≤ s * ε) ∨
    ∃ m : ℕ, m ≤ 3 ∧ Extras X Γ m (s * (2 * (B + ε))) := by
  obtain ⟨γ, hp, hu, hc, hl⟩ := hshort
  have ho : γ ∉ Set.range Γ := by
    rintro ⟨i, rfl⟩
    exact (mul_lt_mul_of_pos_left hea hs).not_ge ((hΓ i).1.trans hl)
  by_cases hd : ∀ i, geodesics.disjoint γ (Γ i)
  · left
    refine ⟨Fin.snoc Γ γ, append X Γ h γ hp hu hc ho hd, ?_, ?_⟩
    · intro i
      exact Fin.snoc_castSucc _ _ _
    simpa only [Fin.snoc_last] using hl
  right
  obtain ⟨m, hm, Δ, hΔ, hsep, he, hL⟩ :=
    ha hg ht (s * B) Γ h (fun i => (hΓ i).2) γ hp hu hc ho (not_forall.mp hd)
  exact ⟨m, hm, Δ, hΔ, hsep, he, fun i => (hL i).trans (by linarith)⟩

theorem discard {m j : ℕ} (Γ : Fin r → C₀) (L : ℝ) (he : j = r + m)
    (Δ : Fin j → C₀) (hΔ : geodesics.GoodTuple Δ) (hsep : topology.Separating Δ)
    (hprefix : ∀ i : Fin r, ∀ t : Fin j, t.val = i.val → Δ t = Γ i)
    (hl : ∀ i, geodesics.length (Δ i) ≤ L) : Extras X Γ m L := by
  subst j
  exact ⟨Δ, hΔ, hsep, fun i => hprefix i _ rfl, hl⟩

theorem crossing (ha : Arc X) (hg : 2 ≤ g) (ht : geodesics.NoSimpleLengthTies (X := X))
    (b : ℝ) (Γ : Fin r → C₀) (h : geodesics.GoodTuple Γ)
    (hΓ : ∀ i, geodesics.length (Γ i) ≤ b)
    (γ : C₀) (hp : geodesics.primitive γ) (hu : geodesics.IsTight γ)
    (hc : geodesics.simple γ) (hl : geodesics.length γ ≤ b) (ho : γ ∉ Set.range Γ)
    (hd : ∃ i, ¬geodesics.disjoint γ (Γ i)) :
    ∃ m : ℕ, m ≤ 4 ∧ Extras X Γ m (4 * b) := by
  obtain ⟨m, hm, Δ, hΔ, hsep, he, hL⟩ := ha hg ht b Γ h hΓ γ hp hu hc ho hd
  exact ⟨m, by omega, Δ, hΔ, hsep, he, fun i => (hL i).trans (by linarith)⟩

theorem pair (ha : Arc X) (hg : 2 ≤ g) (ht : geodesics.NoSimpleLengthTies (X := X))
    (b : ℝ) (Γ : Fin r → C₀) (h : geodesics.GoodTuple Γ)
    (hΓ : ∀ i, geodesics.length (Γ i) ≤ b)
    (γ δ : C₀) (hne : γ ≠ δ) (hp : geodesics.primitive γ) (hp' : geodesics.primitive δ)
    (hu : geodesics.IsTight γ) (hu' : geodesics.IsTight δ)
    (hc : geodesics.simple γ) (hc' : geodesics.simple δ)
    (hl : geodesics.length γ ≤ b) (hl' : geodesics.length δ ≤ b)
    (hd : ¬geodesics.disjoint γ δ) :
    ∃ m : ℕ, m ≤ 4 ∧ Extras X Γ m (4 * b) := by
  by_cases hmem : γ ∈ Set.range Γ
  · obtain ⟨i, rfl⟩ := hmem
    have hi := mt (symmetric X δ (Γ i)) hd
    exact crossing X ha hg ht b Γ h hΓ δ hp' hu' hc' hl' (outside X Γ h δ i hne.symm hi)
      ⟨i, hi⟩
  by_cases hdis : ∀ i, geodesics.disjoint γ (Γ i)
  · let U : Fin (r + 1) → C₀ := Fin.snoc Γ γ
    have he (i : Fin r) : U i.castSucc = Γ i := Fin.snoc_castSucc _ _ _
    have hf : U (Fin.last r) = γ := Fin.snoc_last _ _
    have hU := append X Γ h γ hp hu hc hmem hdis
    have hB (i) : geodesics.length (U i) ≤ b := by
      induction i using Fin.lastCases
      · rw [hf]
        exact hl
      rw [he]
      exact hΓ _
    have hi : ¬geodesics.disjoint δ (U (Fin.last r)) := by
      rw [hf]
      exact mt (symmetric X δ γ) hd
    have ho := outside X U hU δ (Fin.last r) (by rw [hf]; exact hne.symm) hi
    obtain ⟨m, hm, Δ, hΔ, hsep, hpre, hL⟩ := ha hg ht b U hU hB δ hp' hu' hc' ho ⟨_, hi⟩
    refine ⟨m + 1, by omega, discard X Γ _ (by omega) Δ hΔ hsep ?_
      (fun i => (hL i).trans (by linarith))⟩
    intro i t hval
    rw [show t = Fin.castAdd m i.castSucc from Fin.ext hval, hpre, he]
  exact crossing X ha hg ht b Γ h hΓ γ hp hu hc hl hmem (not_forall.mp hdis)

end WP.V5.GenuineChildCut.TightExtension
end
