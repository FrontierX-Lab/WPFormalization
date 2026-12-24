import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Definitions
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.SourceScope
import Papers.WP.Proof.Spectral.Huang.Nonsimple.ActualCoefficientMeasurability

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Topology
universe u v w
namespace WP.V5.Stage1.NonsimpleFunctional
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof Set MeasureTheory

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)

/-- Restore the physical WP volume multiplying the old normalized average.
Even a zero-mass fibre is handled from the actual finite WP measure. -/
theorem rawFibre_eq_volume_mul_average (a k : ℕ) (hs : Stable 0 (a+k))
    (L : Fin k → ℝ) (f : ℝ → ℝ) (T : ℝ) :
    rawFibre M a k hs L f T =
      wpVolume G 0 (a+k) (carrierBoundaryLengths a L) *
        huangCarrierFibre G M 0 a k hs L f T := by
  classical
  by_cases hL : ∀ i, 0<L i
  · simp only [rawFibre,huangCarrierFibre,dite_eq_left hL]
    by_cases hv : wpVolume G 0 (a+k) (carrierBoundaryLengths a L)=0
    · have hn := carrier_boundary_nonneg a k L (fun i => (hL i).le)
      have hm : G.wpMeasure 0 (a+k) (carrierBoundaryLengths a L)=0 :=
        Measure.measure_univ_eq_zero.mp <|
          ((ENNReal.toReal_eq_zero_iff _).mp hv).resolve_right (G.finite_volume _ _ _ hs hn)
      simp only [hm,integral_zero_measure,zero_div,mul_zero]
    · exact (mul_div_cancel₀ _ hv).symm
  · simp only [rawFibre,huangCarrierFibre,dite_eq_right hL,mul_zero]

theorem rawFibre_zero_nonpositive (a k : ℕ) (hs : Stable 0 (a+k))
    (L : Fin k → ℝ) (f : ℝ → ℝ) (T : ℝ) (hL : ¬∀ i,0<L i) :
    rawFibre M a k hs L f T=0 := by
  simp only [rawFibre,dite_eq_right hL]

variable {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B0 : WP.V5.Local.Joint.SourceBundle A hc}
  {W0 : WP.V5.Local.WPSource.ClassicalWPSource B0}
  {Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0}
  {N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M}
  (hreg : ClassicalIntrinsicFibreTarget W0 Slices M N)
include hreg

/-- Original fixed-L Borel input is used explicitly; no new measurability
field or a.e. representative is manufactured for the outer integral. -/
theorem rawFibre_measurable (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Measurable (fun L : Fin k → ℝ => rawFibre M a k hs L f T) := by
  have hV : Measurable (fun L : Fin k → ℝ =>
      wpVolume G 0 (a+k) (carrierBoundaryLengths a (fun i => max (L i) 0))) :=
    wpVolume_comp_measurable G 0 (a+k) hs _
      (carrier_boundary_family_measurable a k _ (by fun_prop))
      (fun L => carrier_boundary_nonneg a k _ (fun i => le_max_right _ _))
  have he : (fun L : Fin k → ℝ => rawFibre M a k hs L f T)=
      (fun L : Fin k → ℝ =>
        wpVolume G 0 (a+k) (carrierBoundaryLengths a (fun i => max (L i) 0)) *
          huangCarrierFibre G M 0 a k hs L f T) := by
    funext L
    rw [rawFibre_eq_volume_mul_average]
    by_cases hL : ∀i,0<L i
    · have hmax : (fun i => max (L i) 0)=L := by
        funext i
        exact max_eq_left (hL i).le
      rw [hmax]
    · simp only [huangCarrierFibre,dite_eq_right hL,mul_zero]
  rw [he]
  exact hV.mul ((hreg.choose_spec.2 0 a k hs hk f T B hf).1)

theorem normalizedFibre_measurable (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Measurable (fun L : Fin k → ℝ => normalizedFibre M a k hs L f T) :=
  measurable_const.mul (rawFibre_measurable M hreg a k hs hk f T B hf)

/-- The original ordinary intrinsic envelope produces both physical support
clauses internally. No carrier-count, expected bound or limit is assumed. -/
theorem rawFibre_support (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    (∀L : Fin k → ℝ, 2*T<∑ i,L i → rawFibre M a k hs L f T=0) ∧
    (2*T/Real.pi<(carrierComplexity 0 a k : ℝ) →
      ∀L : Fin k → ℝ, rawFibre M a k hs L f T=0) := by
  obtain ⟨K,_hK,hb⟩ := hreg
  constructor
  · intro L hlen
    rw [rawFibre_eq_volume_mul_average]
    by_cases hL : ∀i,0<L i
    · rw [((hb 0 a k hs hk f T B hf).2 L hL).2.2.1 hlen,mul_zero]
    · simp only [huangCarrierFibre,dite_eq_right hL,mul_zero]
  · intro hcomplex L
    rw [rawFibre_eq_volume_mul_average]
    by_cases hL : ∀i,0<L i
    · rw [((hb 0 a k hs hk f T B hf).2 L hL).2.2.2 hcomplex,mul_zero]
    · simp only [huangCarrierFibre,dite_eq_right hL,mul_zero]

end WP.V5.Stage1.NonsimpleFunctional
