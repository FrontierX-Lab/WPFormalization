import Papers.WP.Proof.Weighted.V5Foundations.SeparatingEnvelope.ActualSourceSeparatingEnvelope
import Papers.WP.Proof.Marked.V5Foundations.MacroscopicEntropy.ActualMacroscopicEntropy
import Papers.WP.Proof.Intersection.V5Foundations.ActualPointEdgeInitialData
import Papers.WP.Proof.Marked.V5Foundations.ActualDilatonTail
import Papers.WP.Proof.Comparison.V5Foundations.ActualZeroPivotMass
import Papers.WP.Proof.Analysis.V5Foundations.ActualActionDensity
import Papers.WP.Proof.Analysis.V5Foundations.ActualAbelAction
import Papers.WP.Proof.Comparison.V5Foundations.ActualHandleRatios
import Papers.WP.Proof.Comparison.V5Foundations.ActualSeparatingModelMass
import Papers.WP.Proof.Statements
import Papers.WP.Proof.Marked.SignedDilatonMoments
import Papers.WP.Proof.Marked.RatioBounds

/-! Exact endpoint, entropy and finite-tail source components missing from the
existing helper types. Temporary theorem admissions only. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

theorem sonine_nonnegative (t : ℝ) (ht : 0 ≤ t) :
    (∫ v : ℝ in (0)..t, a v/Real.sqrt (t-v)) = Real.sin (2*Real.sqrt t) := by
  exact WP.V5.FoundationsAbelProof.sonine_nonnegative_proved t ht

theorem action_centered_identity (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    action Y = (∫ v : ℝ in Y..T Y, a v*(y₀-v)/Real.sqrt (T Y-v)) ∧ 0 < action Y := by
  exact WP.V5.FoundationsAbelProof.action_centered_identity_proved Y hY

theorem action_density_identifications (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    (H Y (r Y)).re = 3*action Y/(2*Real.rpow (Delta Y) (3/2:ℝ)) ∧
      A Y*a Y*r Y = action Y/Real.sqrt (Delta Y) ∧
      Psi (XR Y) = density Y/2 := by
  exact WP.V5.FoundationsDensityProof.action_density_identifications_proved Y hY

/-- Source zero-pivot bounds use one constant for both exceptional marking
counts and every closed deformation parameter. -/
theorem zero_pivot_mass_uniform_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ g n : ℕ, 2 ≤ g → 1 ≤ n → ∀ Y ∈ Icc (0:ℝ) y₀,
      2/3 ≤ zeroLinearMass Y g n ∧
      (3 ≤ n → zeroLinearMass Y g n ≤ 1) ∧
      (n ≤ 2 → zeroLinearMass Y g n ≤ 1+C/(complexity g n:ℝ)) := by
  exact WP.V5.FoundationsZeroMassProof.zero_pivot_mass_uniform_bounds_proved

/-- Binary entropy with its continuous zero-log-zero convention. -/
def binaryEntropy (t : ℝ) : ℝ := -t*Real.log t-(1-t)*Real.log (1-t)

theorem macroscopic_split_entropy (P : PsiTheory) (p c : ℕ) (hp : 2 ≤ p)
    (hc : c=1 ∨ c=2) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ δ : ℝ, 0 < δ → ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ j : ℕ,
      ε*g ≤ j → 2*j ≤ g → ∀ s ∈ Finset.range (p-c+1), ∀ Y ∈ Icc (0:ℝ) y₀,
        Real.log (W P j (s+c) Y*W P (g-j) (p-s) Y/W P g p Y) ≤
          -2*(g:ℝ)*binaryEntropy ((j:ℝ)/(g:ℝ))+δ*g := by
  exact WP.V5.FoundationsMacroscopicEntropyProof.macroscopic_split_entropy_proved P p c hp hc ε hε hε'

theorem fixed_marking_handle_ratio (P : PsiTheory) (p : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      W P (g-1) (p+1) Y/W P g p Y ≤
        C/(g:ℝ)*(W P (g-1) (p+2) Y/W P g p Y) ∧
      W P (g-1) (p+1) Y/W P g p Y ≤ C/(g:ℝ) := by
  exact WP.V5.FoundationsHandleProof.fixed_marking_handle_ratio_proved P p hp

theorem one_marking_handle_recovery (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      W P (g-1) 2 Y/W P g 1 Y ≤
        C/(g:ℝ)^2*(W P (g-1) 4 Y/W P g 2 Y)*(W P g 2 Y/W P g 1 Y) ∧
      W P (g-1) 2 Y/W P g 1 Y ≤ C/(g:ℝ) := by
  exact WP.V5.FoundationsHandleProof.one_marking_handle_recovery_proved P

/-- The source uses only a fixed absolute moment (order twelve suffices)
for the large-degree tail in the first-correction dilaton sum. -/
theorem dilaton_large_degree_first_correction_tail (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 1 ≤ h → ∀ Y ∈ Icc (0:ℝ) y₀,
      (∑' d : ℕ, if Real.rpow (h:ℝ) (1/4:ℝ) < d then
        |canonicalDilatonCoefficient Y d| *
          (1+|degreeCorrection (d::List.replicate p 0) Y|/(h:ℝ)) else 0) ≤
            C/(h:ℝ)^2 := by
  exact WP.V5.FoundationsDilatonTailProof.dilaton_large_degree_first_correction_tail_proved p

theorem separating_model_mass_exact (g g₁ g₂ : ℕ) (d d₁ d₂ : List ℕ)
    (hg : g₁+g₂=g) (hs : Stable g d.length)
    (hs₁ : Stable g₁ d₁.length) (hs₂ : Stable g₂ d₂.length)
    (hh : complexity g₁ d₁.length+complexity g₂ d₂.length+1=complexity g d.length)
    (hd : d.sum ≤ dimension g d.length) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) (l : ℕ) :
    theta Y l/2*(model g₁ d₁ Y*model g₂ d₂ Y/model g d Y) =
      theta Y l/6 *
      (Real.Gamma (complexity g₁ d₁.length)*Real.Gamma (complexity g₂ d₂.length)/
        Real.Gamma (complexity g d.length)) *
      (harmonicCoeff Y (complexity g₁ d₁.length) (deficit g₁ d₁)*
        harmonicCoeff Y (complexity g₂ d₂.length) (deficit g₂ d₂)/
          harmonicCoeff Y (complexity g d.length) (deficit g d)) := by
  exact WP.V5.FoundationsHandleProof.separating_model_mass_exact_proved g g₁ g₂ d d₁ d₂ hg hs hs₁ hs₂ hh hd Y hY l


/-- Blueprint v5:eq:H37. The complete ordered genus/label sum with the
supremum over actual valid node degrees and eta exactly one twelfth. -/
theorem complete_separating_gamma_envelope :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioc (0:ℝ) c₀,
      ∃ C : ℝ, 0 < C ∧ ∀ g pivot : ℕ, ∀ d : List ℕ, 2 ≤ g →
        (pivot::d).sum ≤ dimension g (d.length+1) →
        (∑ g₁ ∈ Finset.range (g+1), ∑ I ∈ (Finset.range d.length).powerset,
          let n₁ := I.card+1
          let n₂ := d.length-I.card+1
          let h₁ := complexity g₁ n₁
          let h₂ := complexity (g-g₁) n₂
          if Stable g₁ n₁ ∧ Stable (g-g₁) n₂ then
            Real.Gamma h₁*Real.Gamma h₂/Real.Gamma (complexity g (d.length+1)) *
              separatingNodeWeightSup c g pivot d g₁ I *
                Real.exp ((1/12:ℝ)*min h₁ h₂)
          else 0) ≤ C*(1+(inactive (pivot::d):ℝ)) /
            Real.rpow (complexity g (d.length+1)) (3/2:ℝ) := by
  exact WP.V5.FoundationsSeparatingEnvelopeProof.complete_separating_gamma_envelope_proved

/-- Blueprint v5:claim:primitive-low-complexity-bases, remaining scalar
one-point and two-point sequence calculation and exact genus-one initial values. The
other exact initial values and complexity-seven bound use existing declarations. -/
theorem primitive_point_edge_initial_data (P : PsiTheory) :
    StrictMonoOn (pointEdge P) (Ici (1:ℕ)) ∧
    Tendsto (pointEdge P) atTop (𝓝 (1/Real.pi)) ∧
    (∀ g : ℕ, 1 ≤ g → pointEdge P g < 1/Real.pi) ∧
    (1/Real.pi:ℝ) < 8/25 ∧
    pureC P 1 [0,2] = 5/18 ∧ pureC P 1 [0,0,3] = 35/108 ∧
    pureC P 1 [0,0,2,2] = 25/81 := by
  exact WP.V5.FoundationsPointEdgeProof.primitive_point_edge_initial_data_proved P

end WP.V5.Task2.Foundations
