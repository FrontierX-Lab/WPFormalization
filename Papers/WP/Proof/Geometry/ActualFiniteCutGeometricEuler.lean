import Papers.WP.Proof.Geometry.ActualFiniteCutStandardCuspDeletion
import Papers.WP.Proof.Geometry.ActualFiniteCutGaussBonnet
import Papers.WP.Proof.Geometry.ActualFiniteCutEvenJointInclusion

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD

open PrimitiveAxisBridge ConvexDomain WP.Topology
open WP.Geometry.HyperbolicCusps CuspPush PhysicalCuspLabels
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz

/-- Genuine joint comparison with the OLD named Fold Euler, including H₂. -/
theorem oldChi_eq_threeBetti : finiteCutBettiEuler Δ hf F hs hd z hz =
    (Module.finrank ℚ (RationalHomology.group (Q).Point 0) : ℤ) -
      Module.finrank ℚ (RationalHomology.group (Q).Point 1) +
      Module.finrank ℚ (RationalHomology.group (Q).Point 2) := rfl

theorem oldChi_eq_rawBetti : finiteCutBettiEuler Δ hf F hs hd z hz =
    RationalRelativeDisk.bettiEuler (Q).Point := rfl

/-- Each of the three actual homology groups is transported along original Core13. -/
theorem oldChi_eq_pairEuler (Bfree : Set Ke) {g m : ℕ}
    (U : StandardOrientable.PairModel Ke Bfree g m) :
    finiteCutBettiEuler Δ hf F hs hd z hz = (2 : ℤ) - 2 * (g : ℤ) - (m : ℤ) := by
  change StandardOrientable.singularEuler (Q).Point = _
  unfold StandardOrientable.singularEuler
  rw [← finiteCut_core_quotient_finrank Δ F z hz hf hs hd 0,
    ← finiteCut_core_quotient_finrank Δ F z hz hf hs hd 1,
    ← finiteCut_core_quotient_finrank Δ F z hz hf hs hd 2]
  exact U.singular_euler

/-- ONE actual polygon witness supplies the geometric genus, all labels and OLD χQ. -/
theorem exists_geometric_genus_euler :
    ∃ g : ℕ, ∃ Bfree : Set Ke, ∃ m : ℕ,
    ∃ U : StandardOrientable.PairModel Ke Bfree g m,
        Bfree = markedCoreBoundary Δ F hs hd z hz hf ∧
        StandardOrientable.HasPolygonGenus Ke Bfree g ∧
        m = Nat.card (ConnectedComponents (boundary Γ C)) + Nat.card (ParabolicCuspClass Γ) ∧
        finiteCutBettiEuler Δ hf F hs hd z hz = (2 : ℤ) - 2 * (g : ℤ) -
          Nat.card (ParabolicCuspClass Γ) - Nat.card (ConnectedComponents (boundary Γ C)) ∧
        (∀ g' m', StandardOrientable.PairModel Ke Bfree g' m' → g' = g ∧ m' = m) ∧
    ∃ P : (Q).Point ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ),
      (∀ p ∈ boundary Γ C, (P p).val.val = p) ∧
      ∃ SB : (Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) ≃ₜ
          StandardOrientable.boundary g m,
        (∀ v, (SB v).val = U.homeomorph (markedCircleMap Δ F hs hd z hz hf v)) ∧
        ∃ L : ConnectedComponents (StandardOrientable.boundary g m) ≃
            ConnectedComponents (boundary Γ C) ⊕ ParabolicCuspClass Γ,
          (∀ i u, L (ConnectedComponents.mk (SB ⟨i, u⟩)) = i) ∧
          (let Z := U.homeomorph '' neckSet Δ F z hz hf hs hd
           Z = ⋃ c : ParabolicCuspClass Γ,
             range (fun u : AddCircle (cuspClassShift Γ c) => (SB ⟨.inr c, u⟩).val)) ∧
          (∀ x : StandardOrientable.boundary g m,
            x.val ∈ U.homeomorph '' neckSet Δ F z hz hf hs hd ↔
              ∃ c : ParabolicCuspClass Γ, L (ConnectedComponents.mk x) = .inr c) ∧
          ∃ E : (Q).Point ≃ₜ ↥((U.homeomorph '' neckSet Δ F z hz hf hs hd)ᶜ),
            (∀ p, (E p).val = U.homeomorph (P p).val) ∧
            ∀ p, p ∈ boundary Γ C ↔ (E p).val ∈ StandardOrientable.boundary g m := by
  classical
  obtain ⟨_G, _ℓ, _hc, _hsub, _label, _P, _q, _δ, _hq, _hδ, _hδe, _hsmall, _hm,
    g, m, U, hBF, hgen, hcount, hunique, htop⟩ :=
      exists_actual_standard_cusp_deletion Δ F z hz hf hs hd 1 zero_lt_one
  refine ⟨g, _, m, U, hBF, hgen, hcount, ?_, hunique, htop⟩
  have he := oldChi_eq_pairEuler Δ F z hz hf hs hd _ U
  rw [hcount] at he
  omega

/-- Selected only from the proved actual whole-surface standard representation. -/
def geometricGenus : ℕ := (exists_geometric_genus_euler Δ F z hz hf hs hd).choose

/-- Every geometric and point/label witness is retained for this exact chosen genus. -/
theorem geometricGenus_spec :
    let g := geometricGenus Δ F z hz hf hs hd
    ∃ Bfree : Set Ke, ∃ m : ℕ,
    ∃ U : StandardOrientable.PairModel Ke Bfree g m,
        Bfree = markedCoreBoundary Δ F hs hd z hz hf ∧
        StandardOrientable.HasPolygonGenus Ke Bfree g ∧
        m = Nat.card (ConnectedComponents (boundary Γ C)) + Nat.card (ParabolicCuspClass Γ) ∧
        finiteCutBettiEuler Δ hf F hs hd z hz = (2 : ℤ) - 2 * (g : ℤ) -
          Nat.card (ParabolicCuspClass Γ) - Nat.card (ConnectedComponents (boundary Γ C)) ∧
        (∀ g' m', StandardOrientable.PairModel Ke Bfree g' m' → g' = g ∧ m' = m) ∧
    ∃ P : (Q).Point ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ),
      (∀ p ∈ boundary Γ C, (P p).val.val = p) ∧
      ∃ SB : (Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) ≃ₜ
          StandardOrientable.boundary g m,
        (∀ v, (SB v).val = U.homeomorph (markedCircleMap Δ F hs hd z hz hf v)) ∧
        ∃ L : ConnectedComponents (StandardOrientable.boundary g m) ≃
            ConnectedComponents (boundary Γ C) ⊕ ParabolicCuspClass Γ,
          (∀ i u, L (ConnectedComponents.mk (SB ⟨i, u⟩)) = i) ∧
          (let Z := U.homeomorph '' neckSet Δ F z hz hf hs hd
           Z = ⋃ c : ParabolicCuspClass Γ,
             range (fun u : AddCircle (cuspClassShift Γ c) => (SB ⟨.inr c, u⟩).val)) ∧
          (∀ x : StandardOrientable.boundary g m,
            x.val ∈ U.homeomorph '' neckSet Δ F z hz hf hs hd ↔
              ∃ c : ParabolicCuspClass Γ, L (ConnectedComponents.mk x) = .inr c) ∧
          ∃ E : (Q).Point ≃ₜ ↥((U.homeomorph '' neckSet Δ F z hz hf hs hd)ᶜ),
            (∀ p, (E p).val = U.homeomorph (P p).val) ∧
            ∀ p, p ∈ boundary Γ C ↔ (E p).val ∈ StandardOrientable.boundary g m :=
  (exists_geometric_genus_euler Δ F z hz hf hs hd).choose_spec

/-- No other representation of the SAME marked core can change this geometric genus. -/
theorem geometricGenus_unique (Bfree : Set Ke) {g m : ℕ}
    (U : StandardOrientable.PairModel Ke Bfree g m)
    (hBF : Bfree = markedCoreBoundary Δ F hs hd z hz hf) :
    g = geometricGenus Δ F z hz hf hs hd := by
  obtain ⟨B0, m0, U0, hB0, _⟩ := geometricGenus_spec Δ F z hz hf hs hd
  have UM : StandardOrientable.PairModel Ke (markedCoreBoundary Δ F hs hd z hz hf) g m :=
    hBF ▸ U
  have UM0 : StandardOrientable.PairModel Ke (markedCoreBoundary Δ F hs hd z hz hf)
      (geometricGenus Δ F z hz hf hs hd) m0 := hB0 ▸ U0
  exact (StandardOrientable.parameters_unique UM UM0).1

end WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD
