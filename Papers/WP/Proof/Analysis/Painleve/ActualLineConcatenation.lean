import Papers.WP.Proof.Analysis.Painleve.GermSectionCompatibility
import Mathlib.Topology.Piecewise

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set

/-- Literal concatenation of actual line lifts, retaining the old lift exactly
up to the joining time. -/
def appendLineLift (t : ℝ) (Γ Λ : ℝ → SolutionGerm) (x : ℝ) : SolutionGerm :=
  if x≤t then Γ x else Λ (x-t)

theorem appendLineLift_left (t : ℝ) (Γ Λ : ℝ → SolutionGerm) {x : ℝ} (hx : x≤t) :
    appendLineLift t Γ Λ x=Γ x := ite_eq_left hx

theorem appendLineLift_right {t : ℝ} {Γ Λ : ℝ → SolutionGerm} (hjoin : Γ t=Λ 0)
    {x : ℝ} (hx : 0≤x) : appendLineLift t Γ Λ (t+x)=Λ x := by
  rcases eq_or_lt_of_le hx with rfl|hxpos
  · simpa only [appendLineLift,add_zero,le_refl,ite_true] using hjoin
  · rw [appendLineLift,ite_eq_right (by linarith)]
    congr 1
    ring

/-- Actual endpoint germ compatibility makes the piecewise lift continuous,
including zero-length pieces and both one-sided interval endpoints. -/
theorem appendLineLift_continuousOn {t u : ℝ} {Γ Λ : ℝ → SolutionGerm}
    (hΓ : ContinuousOn Γ (Icc 0 t)) (hΛ : ContinuousOn Λ (Icc 0 u))
    (hjoin : Γ t=Λ 0) : ContinuousOn (appendLineLift t Γ Λ) (Icc 0 (t+u)) := by
  change ContinuousOn (Set.piecewise (Iic t) Γ (fun x => Λ (x-t))) (Icc 0 (t+u))
  apply ContinuousOn.piecewise
  · intro x hx
    have hxt : x=t := by simpa only [frontier_Iic,mem_singleton_iff] using hx.2
    subst x
    simpa only [sub_self] using hjoin
  · apply hΓ.mono
    intro x hx
    have hxt : x≤t := by simpa only [closure_Iic,mem_Iic] using hx.2
    exact ⟨hx.1.1,hxt⟩
  · apply hΛ.comp (continuous_id.sub continuous_const).continuousOn
    intro x hx
    have htx : t≤x := by simpa only [compl_Iic,closure_Ioi,mem_Ici] using hx.2
    change 0≤x-t ∧ x-t≤u
    exact ⟨sub_nonneg.mpr htx,by linarith [hx.1.2]⟩

/-- Concatenation preserves the exact affine base line; the compatibility used
for continuity is equality of actual germs. -/
theorem appendLineLift_point {t u : ℝ} {Γ Λ : ℝ → SolutionGerm} {z₀ d : ℂ}
    (hΓ : ∀ x∈Icc 0 t, (Γ x).point=z₀+(x : ℂ)*d)
    (hΛ : ∀ x∈Icc 0 u, (Λ x).point=(z₀+(t : ℂ)*d)+(x : ℂ)*d)
    {x : ℝ} (hx : x∈Icc 0 (t+u)) :
    (appendLineLift t Γ Λ x).point=z₀+(x : ℂ)*d := by
  by_cases hxt : x≤t
  · rw [appendLineLift_left t Γ Λ hxt]
    exact hΓ x ⟨hx.1,hxt⟩
  · rw [appendLineLift,ite_eq_right hxt,hΛ (x-t) ⟨by linarith,by linarith [hx.2]⟩,Complex.ofReal_sub]
    ring

end WP.Analysis.PainleveGerms.SolutionGerm
