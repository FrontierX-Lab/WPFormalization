import Papers.WP.Proof.Geometry.ActualFiniteCutGeometricEuler

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD

open PrimitiveAxisBridge ConvexDomain WP.Topology WP.External.HyperbolicPacking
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
local notation "GQ" => primitiveGeometryOfFiniteCut Δ hf F hs hd z hz
local notation "g" => geometricGenus Δ F z hz hf hs hd
local notation "n" => Nat.card (ParabolicCuspClass Γ)
local notation "b" => Nat.card (ConnectedComponents (boundary Γ C))

theorem geometricGenus_euler :
    finiteCutBettiEuler Δ hf F hs hd z hz = (2 : ℤ) - 2 * (g : ℤ) - (n : ℤ) - (b : ℤ) := by
  obtain ⟨_Bfree, _m, _U, _hBF, _hgen, _hcount, heuler, _⟩ :=
    geometricGenus_spec Δ F z hz hf hs hd
  exact heuler

theorem original_area_pos : 0 < (Q).area univ := by
  change 0 < canonicalArea Γ C univ
  apply canonicalArea_pos Γ C z (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
  rw [pieceDomain_interior_eq_component Δ F z hz]
  exact mem_cutComponent Δ F z hz

theorem oldChi_negative : finiteCutBettiEuler Δ hf F hs hd z hz < 0 := by
  have hpos : 0 < ((Q).area univ).toReal :=
    ENNReal.toReal_pos (original_area_pos Δ F z hz hf hs hd).ne' (Q).finite_area
  rw [finiteCut_gauss_bonnet Δ hf F hs hd z hz] at hpos
  have hp := Real.pi_pos
  have hc : (finiteCutBettiEuler Δ hf F hs hd z hz : ℝ) < 0 := by nlinarith
  exact_mod_cast hc

theorem geometric_stability : 2 < 2 * g + n + b := by
  have he := geometricGenus_euler Δ F z hz hf hs hd
  have hn := oldChi_negative Δ F z hz hf hs hd
  omega

/-- Original B, with genus selected from the proved actual whole-Q standard model. -/
def borderedGeometry : BorderedGeometry.{0, 0} where
  surface := Q
  curves := GQ
  genus := g
  cusps := n
  boundaries := b
  euler_negative := by have h := geometric_stability Δ F z hz hf hs hd; omega
  negativeEuler := 2 * g + n + b - 2
  euler_eq := by have h := geometric_stability Δ F z hz hf hs hd; omega
  gauss_bonnet := by
    rw [finiteCut_area_betti_euler Δ hf F hs hd z hz]
    congr 1
    have hsN : 2 ≤ 2 * g + n + b := (geometric_stability Δ F z hz hf hs hd).le
    rw [Nat.cast_sub hsN]
    have he : (finiteCutBettiEuler Δ hf F hs hd z hz : ℝ) =
        2 - 2 * (g : ℝ) - (n : ℝ) - (b : ℝ) := by
      exact_mod_cast geometricGenus_euler Δ F z hz hf hs hd
    rw [he]
    push_cast
    ring

/-- All original data fields are bound to the SAME objects and actual geometric labels. -/
theorem borderedGeometry_fields :
    (borderedGeometry Δ F z hz hf hs hd).surface = Q ∧
      (borderedGeometry Δ F z hz hf hs hd).curves = GQ ∧
      (borderedGeometry Δ F z hz hf hs hd).genus = g ∧
      (borderedGeometry Δ F z hz hf hs hd).cusps = n ∧
      (borderedGeometry Δ F z hz hf hs hd).boundaries = b ∧
      (borderedGeometry Δ F z hz hf hs hd).negativeEuler = 2 * g + n + b - 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem borderedGeometry_oldChi : finiteCutBettiEuler Δ hf F hs hd z hz =
    (2 : ℤ) - 2 * ((borderedGeometry Δ F z hz hf hs hd).genus : ℤ) -
      (borderedGeometry Δ F z hz hf hs hd).cusps -
        (borderedGeometry Δ F z hz hf hs hd).boundaries :=
  geometricGenus_euler Δ F z hz hf hs hd

/-- The actual B.genus retains the whole-Q standard cusp-deletion witness. -/
theorem borderedGeometry_genus_semantics :
    let genus0 := (borderedGeometry Δ F z hz hf hs hd).genus
    ∃ Bfree : Set Ke, ∃ m : ℕ,
    ∃ U : StandardOrientable.PairModel Ke Bfree genus0 m,
        Bfree = markedCoreBoundary Δ F hs hd z hz hf ∧
        StandardOrientable.HasPolygonGenus Ke Bfree genus0 ∧
        m = Nat.card (ConnectedComponents (boundary Γ C)) + Nat.card (ParabolicCuspClass Γ) ∧
        finiteCutBettiEuler Δ hf F hs hd z hz = (2 : ℤ) - 2 * (genus0 : ℤ) -
          Nat.card (ParabolicCuspClass Γ) - Nat.card (ConnectedComponents (boundary Γ C)) ∧
        (∀ g' m', StandardOrientable.PairModel Ke Bfree g' m' → g' = genus0 ∧ m' = m) ∧
    ∃ P : (Q).Point ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ),
      (∀ p ∈ boundary Γ C, (P p).val.val = p) ∧
      ∃ SB : (Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) ≃ₜ
          StandardOrientable.boundary genus0 m,
        (∀ v, (SB v).val = U.homeomorph (markedCircleMap Δ F hs hd z hz hf v)) ∧
        ∃ L : ConnectedComponents (StandardOrientable.boundary genus0 m) ≃
            ConnectedComponents (boundary Γ C) ⊕ ParabolicCuspClass Γ,
          (∀ i u, L (ConnectedComponents.mk (SB ⟨i, u⟩)) = i) ∧
          (let Z := U.homeomorph '' neckSet Δ F z hz hf hs hd
           Z = ⋃ c : ParabolicCuspClass Γ,
             range (fun u : AddCircle (cuspClassShift Γ c) => (SB ⟨.inr c, u⟩).val)) ∧
          (∀ x : StandardOrientable.boundary genus0 m,
            x.val ∈ U.homeomorph '' neckSet Δ F z hz hf hs hd ↔
              ∃ c : ParabolicCuspClass Γ, L (ConnectedComponents.mk x) = .inr c) ∧
          ∃ E : (Q).Point ≃ₜ ↥((U.homeomorph '' neckSet Δ F z hz hf hs hd)ᶜ),
            (∀ p, (E p).val = U.homeomorph (P p).val) ∧
            ∀ p, p ∈ boundary Γ C ↔ (E p).val ∈ StandardOrientable.boundary genus0 m :=
  geometricGenus_spec Δ F z hz hf hs hd

end WP.Geometry.HyperbolicModel.FiniteCut.OriginalBD
