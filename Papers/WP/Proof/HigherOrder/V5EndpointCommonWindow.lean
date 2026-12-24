import Papers.WP.Proof.Analysis.V5GevreyWindowExtension
import Papers.WP.Proof.HigherOrder.EndpointGevreyMatching

/-! The actual fixed-marking endpoint expansions with constants depending on p
and a truncation window chosen independently of p. No interpolation or free
endpoint model is introduced. -/
noncomputable section
namespace WP.HigherOrder.V5
open Filter PowerSeries
open scoped Topology

lemma endpoint_complexity_tendsto (p : ℕ) :
    Tendsto (fun g : ℕ => (complexity g p : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+2)] with g hg
  dsimp [complexity]
  omega

lemma endpoint_base_scale_tendsto :
    Tendsto (fun g : ℕ => ((2*g-2:ℕ):ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+2)] with g hg
  omega

lemma shifted_zero_instanton_gevrey_sequence (p : ℕ) :
    Analysis.GevreyOneSequence (fun g : ℕ => (complexity g p : ℝ))
      External.normalizedZeroInstanton (complexityShift p endpointZ) := by
  have he := Analysis.GevreyOneSequence.shift (fun g : ℕ => ((2*g-2:ℕ):ℝ)) _
    endpoint_base_scale_tendsto endpointZ normalizedZeroInstanton_gevrey_one_sequence (p:ℝ)
  change Analysis.GevreyOneSequence (fun g : ℕ => ((2*g-2:ℕ):ℝ)+(p:ℝ))
    External.normalizedZeroInstanton (complexityShift p endpointZ) at he
  apply Analysis.GevreyOneSequence.congr_scale _ _ _ _ he
  filter_upwards [eventually_ge_atTop 2] with g hg
  rw [complexity, show 2*g+p-2=(2*g-2)+p by omega, Nat.cast_add]

/-- Full fixed-p endpoint clause, including every genus g≥2 and every order K.
The constants still depend on p, while no p-dependent window remains. -/
lemma endpoint_fixed_marking_all_orders (P : PsiTheory) (p : ℕ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ g K : ℕ, 2 ≤ g →
      |External.normalizedZeroInstanton g-
        Analysis.inversePowerTruncation (complexityShift p endpointZ) K (complexity g p)| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) ∧
      |Real.log (exactEndpoint P g p)-
        Analysis.inversePowerTruncation (finiteLog (endpointSeries p)) K (complexity g p)| +
      |exactEndpoint P g p-
        Analysis.inversePowerTruncation (endpointSeries p) K (complexity g p)| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
  obtain ⟨Cz,Bz,hCz,hBz,hz⟩ := Analysis.GevreyOneSequence.all_orders _ _
    (endpoint_complexity_tendsto p) _ (shifted_zero_instanton_gevrey_sequence p)
  obtain ⟨Cl,Bl,hCl,hBl,hl⟩ := Analysis.GevreyOneSequence.all_orders _ _
    (endpoint_complexity_tendsto p) _ (exactEndpointLog_gevrey_one_sequence P p)
  obtain ⟨Ce,Be,hCe,hBe,he⟩ := Analysis.GevreyOneSequence.all_orders _ _
    (endpoint_complexity_tendsto p) _ (exactEndpoint_gevrey_one_sequence P p)
  let C : ℝ := Cz+Cl+Ce
  let B : ℝ := Bz+Bl+Be
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C,B,hC,hB,?_⟩
  intro g K hg
  have hh : 0 < (complexity g p:ℝ) := by
    have : 0 < complexity g p := by dsimp [complexity]; omega
    exact_mod_cast this
  have hbz : Bz ≤ B := by dsimp [B]; linarith
  have hbl : Bl ≤ B := by dsimp [B]; linarith
  have hbe : Be ≤ B := by dsimp [B]; linarith
  constructor
  · apply (hz g hh K).trans
    have : Cz ≤ C := by dsimp [C]; linarith
    gcongr
  · calc
      _ ≤ Cl*Bl^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) +
          Ce*Be^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) :=
        add_le_add (hl g hh K) (he g hh K)
      _ ≤ Cl*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) +
          Ce*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by gcongr
      _ = (Cl+Ce)*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by ring
      _ ≤ _ := by
        have : Cl+Ce ≤ C := by dsimp [C]; linarith
        gcongr

/-- The common c₀ may be fixed before p. This is exactly the fixed-marking
conjunct of the stronger source endpoint theorem, with its actual coefficients. -/
lemma endpoint_fixed_marking_common_window (P : PsiTheory) (c₀ : ℝ) :
    ∀ p : ℕ, ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ g K : ℕ, 2 ≤ g →
      (K:ℝ) ≤ c₀*(g:ℝ) →
      |External.normalizedZeroInstanton g-
        Analysis.inversePowerTruncation (complexityShift p endpointZ) K (complexity g p)| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) ∧
      |Real.log (exactEndpoint P g p)-
        Analysis.inversePowerTruncation (finiteLog (endpointSeries p)) K (complexity g p)| +
      |exactEndpoint P g p-
        Analysis.inversePowerTruncation (endpointSeries p) K (complexity g p)| ≤
        C*B^(K+1)*((K+1).factorial:ℝ)/(complexity g p:ℝ)^(K+1) := by
  intro p
  obtain ⟨C,B,hC,hB,hall⟩ := endpoint_fixed_marking_all_orders P p
  exact ⟨C,B,hC,hB,fun g K hg _ => hall g K hg⟩

end WP.HigherOrder.V5
