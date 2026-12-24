import Papers.WP.Proof.Analysis.Painleve.FiniteContinuationStage
import Papers.WP.Proof.Analysis.Painleve.UnitLineGeometry

noncomputable section
namespace WP.Analysis.PainleveLineContinuation
open Set PainleveGerms PainleveGerms.SolutionGerm
open scoped NNReal

/-- An actual finite stage extends by the independently constructed original
ODE solution until the goal or a genuine first threshold hit. Its energy bound
is derived from the old finite detour and the new actual regular segment. -/
theorem FiniteStage.extend_to_threshold {g : SolutionGerm} {d : ℂ} {L s : ℝ} {n : ℕ}
    (S : FiniteStage g d L s n) (hs : 0<s) (hd : ‖d‖=1) (hbefore : S.endpoint<L) :
    ∃ x∈Ioc S.endpoint L, ∃ Γ : ℝ → SolutionGerm,
      Γ 0=g ∧ ContinuousOn Γ (Icc 0 x) ∧
      (∀ t∈Icc 0 x, (Γ t).point=g.point+(t : ℂ)*d) ∧
      (∀ t≤S.endpoint, Γ t=S.lift t) ∧
      (∀ t∈Icc S.endpoint x, Regular (Γ t) ∧ ‖value (Γ t)‖≤(s^2)⁻¹) ∧
      (x=L ∨ ‖value (Γ x)‖=(s^2)⁻¹) ∧
      ‖energyValue (Γ x)‖≤‖energyValue g‖+12*(Real.pi*L)*(s^2)⁻¹ := by
  let T : ℝ≥0 := ⟨L-S.endpoint,by linarith⟩
  let A : ℝ≥0 := ⟨(s^2)⁻¹,by positivity⟩
  obtain ⟨τ,hτ,hpos,Λ,hΛ₀,hΛcont,hΛbase,hΛreg,hΛvalue,_hbeforeΛ,hend,henergy⟩ :=
    PainleveCutoff.exists_regular_line_lift_until_value_threshold A T d
      (S.lift S.endpoint) S.endpoint_regular S.endpoint_small
  have hτpos : 0<τ := hpos (by change 0<L-S.endpoint; linarith)
  have hτL : τ≤L-S.endpoint := hτ.2
  have hx : S.endpoint+τ∈Ioc S.endpoint L := ⟨by linarith,by linarith⟩
  let Γ := appendLineLift S.endpoint S.lift Λ
  have hjoin : S.lift S.endpoint=Λ 0 := hΛ₀.symm
  have hlast : Γ (S.endpoint+τ)=Λ τ := appendLineLift_right hjoin hτ.1
  have hkeep : ∀ t≤S.endpoint, Γ t=S.lift t := fun _ ht => appendLineLift_left _ _ _ ht
  have hnew : ∀ t∈Icc S.endpoint (S.endpoint+τ), Γ t=Λ (t-S.endpoint) := by
    intro t ht
    have he := appendLineLift_right hjoin (sub_nonneg.mpr ht.1)
    simpa only [add_sub_cancel] using he
  have hcase : S.endpoint+τ=L ∨ ‖value (Γ (S.endpoint+τ))‖=(s^2)⁻¹ := by
    rcases hend with hgoal|hhit
    · left
      change τ=L-S.endpoint at hgoal
      linarith
    · right
      rw [hlast]
      exact hhit
  refine ⟨S.endpoint+τ,hx,Γ,?_,appendLineLift_continuousOn S.continuous hΛcont hjoin,?_,hkeep,?_,hcase,?_⟩
  · rw [hkeep 0 S.endpoint_nonneg,S.initial]
  · apply appendLineLift_point S.base
    intro t ht
    rw [hΛbase t ht,S.base _ ⟨S.endpoint_nonneg,le_rfl⟩]
  · intro t ht
    rw [hnew t ht]
    have htΛ : t-S.endpoint∈Icc 0 τ := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact ⟨hΛreg _ htΛ,hΛvalue _ htΛ⟩
  · have he := henergy τ ⟨hτ.1,le_rfl⟩
    rw [hd,mul_one] at he
    have hb := threshold_energy_budget (A := (s^2)⁻¹) (K := ‖energyValue g‖)
      (q := S.endpoint) (t := τ) (L := L) (by positivity) hτ.1 hx.2
      (S.energy_bound hs hd) he
    rw [hlast]
    exact hb

end WP.Analysis.PainleveLineContinuation
