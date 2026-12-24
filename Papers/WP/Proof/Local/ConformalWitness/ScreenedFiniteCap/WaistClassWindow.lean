import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ShortCapWindow
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount

/-! Distinct actual primitive waist classes remain distinct when the
short reconstructed surface is compared with the ambient surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordGraphBorel WP.V5.Local.FullWordCut WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.V5.Local.BallBorel

/-- Conjugacy of two nearby genuine waist representatives is already
read in the same finite full window. Moving the conjugator uses only
powers of the original simple waist. -/
theorem waist_cuspConjugate_agrees_of_fullWindow
    (Γ K : SurfaceGroup) (hK : K.val.group ≤ Γ.val.group)
    (n : ℕ) (hWin : actualFullWindow K n = actualFullWindow Γ n)
    (a b : PSL2) (ha : a ∈ Γ.val.group) (hSimple : hasSimpleWaistTrace Γ a)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P)
    (hTr : ∀ s, a • f s = f (s + P))
    (R S : ℝ) (x y : ℍ) (hx : x ∈ axisSet a) (hy : y ∈ axisSet b)
    (hxD : dist UpperHalfPlane.I x ≤ R) (hyD : dist UpperHalfPlane.I y ≤ S)
    (hBudget : R + S + P ≤ n) :
    cuspConjugate K a b ↔ cuspConjugate Γ a b := by
  constructor
  · rintro ⟨d, hd, he⟩
    exact ⟨d, hK hd, he⟩
  · rintro ⟨d, hd, he⟩
    have hyA : y ∈ (fun z : ℍ => d • z) '' axisSet a := by
      rcases he with he | he
      · rwa [he, axisSet_conjugate] at hy
      · rwa [he, axisSet_conjugate, axisSet_inv] at hy
    have hY' : y ∈ translatedAxis Γ a := by
      obtain ⟨z, hz, rfl⟩ := hyA
      exact mem_iUnion.mpr ⟨⟨d, hd⟩, z, hz, rfl⟩
    obtain ⟨g, hg, hWinG, hgA⟩ :=
      (mem_translatedAxis_iff_window Γ a ha f hf P hP hTr R S x y hx hxD hyD).mp hY'
    have hgK : g ∈ K.val.group := by
      have hDisp : displacement g ≤ n := (show displacement g ≤ _ from hWinG).trans hBudget
      have hh := (mem_actualFullWindow Γ n g).mpr ⟨hg, hDisp⟩
      rw [← hWin] at hh
      exact ((mem_actualFullWindow K n g).mp hh).1
    have hD₁ : d⁻¹ • y ∈ axisSet a := by
      obtain ⟨z, hz, rfl⟩ := hyA
      rwa [inv_smul_smul]
    let u := d⁻¹ * g
    have hU : u ∈ Γ.val.group := Γ.val.group.mul_mem (Γ.val.group.inv_mem hd) hg
    have hUpt : u • (g⁻¹ • y) = d⁻¹ • y := by simp only [u, mul_smul, smul_inv_smul]
    have hHit : (axisSet a ∩ axisSet (u * a * u⁻¹)).Nonempty := by
      refine ⟨d⁻¹ • y, hD₁, ?_⟩
      rw [axisSet_conjugate]
      exact ⟨g⁻¹ • y, hgA, hUpt⟩
    obtain ⟨m, hm⟩ := hSimple u hU hHit
    have hG : g = d * a ^ m := by
      rw [← hm]
      dsimp only [u]
      group
    have hAct (c : PSL2) (hc : Commute (a ^ m) c) :
        g * c * g⁻¹ = d * c * d⁻¹ := by
      rw [hG]
      calc
        _ = d * ((a ^ m * c) * (a ^ m)⁻¹) * d⁻¹ := by group
        _ = _ := by rw [hc.eq]; group
    refine ⟨g, hgK, ?_⟩
    rcases he with he | he
    · exact Or.inl (he.trans (hAct a ((Commute.refl a).zpow_left m)).symm)
    · exact Or.inr (he.trans (hAct a⁻¹ ((Commute.refl a).zpow_left m).inv_right).symm)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
