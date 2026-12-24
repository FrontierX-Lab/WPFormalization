import Papers.WP.Proof.Tight.JointTightExtension

/-! A bounded number of additional coordinates suffices. The wider fixed
window counts both traversals of an arc and the two perpendiculars to
the return axis. Its value is independent of both genus and cusp count. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightBudget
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

def Self : Prop :=
  ∀ {r : ℕ}, 2 ≤ g → geodesics.NoSimpleLengthTies (X := X) →
    ∀ δ : ℝ, 0 < δ →
    (∀ γ : C₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ →
      δ < geodesics.length γ) →
    ∀ (b : ℝ) (Γ : Fin r → C₀), geodesics.GoodTuple Γ →
    (∀ i, geodesics.length (Γ i) ≤ b) → ∀ γ : C₀,
    geodesics.primitive γ → geodesics.IsTight γ → geodesics.length γ ≤ b →
    ¬geodesics.simple γ → ∃ m ≤ 4, Extras X Γ m (2 * (b + (b + 4 / δ)))

def window (B ε : ℝ) : ℝ := 4 * B + 8 / ε

lemma positive {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) : 0 < window B ε := by
  unfold window
  positivity

lemma grow {b c : ℝ} (h : b ≤ c) {Γ : Fin r → C₀} {m : ℕ} (hx : Extras X Γ m b) :
    Extras X Γ m c := by
  obtain ⟨Δ,hΔ,hsep,hpre,hl⟩ := hx
  exact ⟨Δ,hΔ,hsep,hpre,fun i => (hl i).trans h⟩

theorem cover (ha : Arc X) (hn : Self X) (hg : 2 ≤ g)
    (ht : geodesics.NoSimpleLengthTies (X := X)) (s ε B : ℝ)
    (hs : 1 ≤ s) (he : 0 < ε) (Γ : Fin r → C₀) (hΓ : geodesics.GoodTuple Γ)
    (hbound : ∀ i, geodesics.length (Γ i) ≤ s * B)
    (hshort : ∀ γ : C₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ →
      s * ε < geodesics.length γ)
    (hbad : BadConfiguration geodesics X (s * B)) :
    ∃ m ≤ 4, Extras X Γ m (s * window B ε) := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have h₁ : 2 * (s * B + (s * B + 4 / (s * ε))) ≤ s * window B ε := by
    have h₀ : 4 / (s * ε) ≤ 4 / ε :=
      div_le_div_of_nonneg_left (by norm_num) he (le_mul_of_one_le_left he.le hs)
    unfold window
    linarith [le_mul_of_one_le_left (by positivity : 0 ≤ 8 / ε) hs,
      show 8 / ε = 2 * (4 / ε) by ring]
  have haux (γ : C₀) (hp : geodesics.primitive γ) (hu : geodesics.IsTight γ)
      (hl : geodesics.length γ ≤ s * B) (hc : ¬geodesics.simple γ) :
      ∃ m ≤ 4, Extras X Γ m (s * window B ε) := by
    obtain ⟨m,hm,h⟩ := hn hg ht _ (mul_pos hs' he) hshort _ Γ hΓ hbound γ hp hu hl hc
    exact ⟨m,hm,grow X h₁ h⟩
  rcases hbad with ⟨γ,hp,hu,hl,hc⟩ | ⟨γ,δ,hd,hp,hp',hu,hu',hl,hl',hx⟩
  · exact haux γ hp hu hl hc
  by_cases hc : geodesics.simple γ
  · by_cases hc' : geodesics.simple δ
    · obtain ⟨m,hm,h⟩ := pair X ha hg ht _ Γ hΓ hbound γ δ hd hp hp' hu hu' hc hc' hl hl' hx
      exact ⟨m,hm,grow X (le_trans (by linarith [show 0 < 4 / (s * ε) by positivity]) h₁) h⟩
    exact haux δ hp' hu' hl' hc'
  exact haux γ hp hu hl hc

end WP.V5.GenuineChildCut.TightBudget
end
