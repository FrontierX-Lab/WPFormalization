import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltySector
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalUnionBound

/-! The six original Appendix R sector sums, with each term now evaluated
on the genuinely cut WP source tuple. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DenseCuspZero

open WP WP.External WP.External.HyperbolicPacking WP.RandomGeometry
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.DenseGeometry

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (labels : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

local notation "WP₀" => G.Moduli g n (fun _ => 0)

def nativeLargePenaltyCount (R H : ℕ) (u θ : ℝ) (X : WP₀) : ℝ≥0∞ :=
  ∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1),
    ∑ l ∈ Finset.range (r+1), ∑ v ∈ Finset.range (r+1), ∑ w ∈ Finset.Icc 1 r,
      if 1 ≤ complexity h r then nativeUnorderedPenaltySectorCount A hc T (r:=r) labels h l v w θ
        (4*Real.pi*u*(complexity h r:ℝ)) X else 0

def nativeSmallPenaltyRowCount (r l w B : ℕ) (u θ : ℝ) (X : WP₀) : ℝ≥0∞ :=
  ∑ h ∈ Finset.Icc 1 B, nativeUnorderedPenaltySectorCount A hc T (r:=r) labels h l 0 w θ
    (4*Real.pi*u*((2*h+r-2:ℕ):ℝ)) X

def nativeNoComplementPenaltyCount (R : ℕ) (u θ : ℝ) (X : WP₀) : ℝ≥0∞ :=
  ∑ l ∈ Finset.range (R+1), ∑ v ∈ Finset.range (g+1),
    if 0 < l+2*v then nativeUnorderedPenaltySectorCount A hc T (r:=l+2*v) labels (g-v) l v 0 θ
      (4*Real.pi*u*((2*g-2+l:ℕ):ℝ)) X else 0

/-- The original six rows, evaluated on actual native cut shapes. -/
def nativePhysicalPenaltyCounts (u θ : ℝ) (X : WP₀) : Fin 6 → ℝ≥0∞ :=
  ![nativeLargePenaltyCount A hc T labels (3*g+n-3) g u θ X,
    nativeSmallPenaltyRowCount A hc T labels 1 0 1 (g-1) u θ X,
    nativeSmallPenaltyRowCount A hc T labels 2 1 1 (g-1) u θ X,
    nativeSmallPenaltyRowCount A hc T labels 2 0 1 (g-2) u θ X,
    nativeSmallPenaltyRowCount A hc T labels 2 0 2 (g-2) u θ X,
    nativeNoComplementPenaltyCount A hc T labels (3*g+n-3) u θ X]

private theorem finite_sum_moment_congr {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset I) (f g : I → Ω → ℝ≥0∞)
    (h : ∀ i ∈ S, Measurable (f i) ∧ Measurable (g i) ∧
      (∫⁻ x, f i x ∂μ) = ∫⁻ x, g i x ∂μ) :
    Measurable (fun x => ∑ i ∈ S, f i x) ∧ Measurable (fun x => ∑ i ∈ S, g i x) ∧
      (∫⁻ x, ∑ i ∈ S, f i x ∂μ) = ∫⁻ x, ∑ i ∈ S, g i x ∂μ := by
  refine ⟨Finset.measurable_sum S (fun i hi => (h i hi).1),
    Finset.measurable_sum S (fun i hi => (h i hi).2.1), ?_⟩
  rw [lintegral_finsetSum _ (fun i hi => (h i hi).1), lintegral_finsetSum _ (fun i hi => (h i hi).2.1)]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2.2

variable (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)

include RG MI Slices in
/-- Each of the six genuine physical count integrals is the corresponding
existing Appendix R scalar count integral, with its original constants. -/
theorem native_physical_penalty_counts_integrals
    (hst : WP.Stable g n) (hLabels : SourceLabelsAgree A hc labels W₀ hst)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (u θ : ℝ) (i : Fin 6) :
    Measurable (fun X : WP₀ => nativePhysicalPenaltyCounts A hc T labels u θ X i) ∧
      (∫⁻ X, nativePhysicalPenaltyCounts A hc T labels u θ X i ∂wpProbability G g n) =
        ∫⁻ X, physicalPenaltyCounts T u θ X i ∂wpProbability G g n := by
  let μ := wpProbability G g n
  have hs (r h l v w : ℕ) (L : ℝ) :=
    native_penalty_sector_count_integral_eq A hc T (r:=r) labels RG MI W₀ Slices hst hLabels h11 h20 h l v w θ L
  have hm (r h l v w : ℕ) (L : ℝ) :=
    unordered_penalty_sector_count_measurable T (g:=g) (n:=n) (r:=r) RG MI h l v w θ L
  have hSector (r h l v w : ℕ) (L : ℝ) :
      Measurable (nativeUnorderedPenaltySectorCount A hc T (r:=r) labels h l v w θ L) ∧
      Measurable (unorderedPenaltySectorCount T (r:=r) h l v w θ L : WP₀ → ℝ≥0∞) ∧
      (∫⁻ X, nativeUnorderedPenaltySectorCount A hc T (r:=r) labels h l v w θ L X ∂μ) =
        ∫⁻ X, unorderedPenaltySectorCount T (r:=r) h l v w θ L X ∂μ :=
    ⟨(hs r h l v w L).1, hm r h l v w L, (hs r h l v w L).2⟩
  have hGuard (guard : Prop) [Decidable guard] (r h l v w : ℕ) (L : ℝ) :
      Measurable (fun X : WP₀ => if guard then nativeUnorderedPenaltySectorCount A hc T (r:=r) labels h l v w θ L X else 0) ∧
      Measurable (fun X : WP₀ => if guard then unorderedPenaltySectorCount T (r:=r) h l v w θ L X else 0) ∧
      (∫⁻ X : WP₀, (if guard then nativeUnorderedPenaltySectorCount A hc T (r:=r) labels h l v w θ L X else 0) ∂μ) =
        ∫⁻ X : WP₀, (if guard then unorderedPenaltySectorCount T (r:=r) h l v w θ L X else 0) ∂μ := by
    by_cases he : guard
    · simpa only [ite_eq_left he] using hSector r h l v w L
    · simp only [ite_eq_right he]
      exact ⟨measurable_const, measurable_const, trivial⟩
  have hLarge (R H : ℕ) :
      Measurable (nativeLargePenaltyCount A hc T labels R H u θ) ∧
      Measurable (largePhysicalPenaltyCount T R H u θ : WP₀ → ℝ≥0∞) ∧
      (∫⁻ X, nativeLargePenaltyCount A hc T labels R H u θ X ∂μ) =
        ∫⁻ X, largePhysicalPenaltyCount T R H u θ X ∂μ := by
    unfold nativeLargePenaltyCount largePhysicalPenaltyCount
    apply finite_sum_moment_congr μ
    intro r _
    apply finite_sum_moment_congr μ
    intro h _
    apply finite_sum_moment_congr μ
    intro l _
    apply finite_sum_moment_congr μ
    intro v _
    apply finite_sum_moment_congr μ
    intro w _
    exact hGuard (1 ≤ complexity h r) r h l v w _
  have hSmall (r l w B : ℕ) :
      Measurable (nativeSmallPenaltyRowCount A hc T labels r l w B u θ) ∧
      Measurable (smallPhysicalPenaltyRowCount T r l w B u θ : WP₀ → ℝ≥0∞) ∧
      (∫⁻ X, nativeSmallPenaltyRowCount A hc T labels r l w B u θ X ∂μ) =
        ∫⁻ X, smallPhysicalPenaltyRowCount T r l w B u θ X ∂μ := by
    unfold nativeSmallPenaltyRowCount smallPhysicalPenaltyRowCount
    apply finite_sum_moment_congr μ
    intro h _
    exact hSector r h l 0 w _
  have hNo (R : ℕ) :
      Measurable (nativeNoComplementPenaltyCount A hc T labels R u θ) ∧
      Measurable (noComplementPhysicalPenaltyCount T R u θ : WP₀ → ℝ≥0∞) ∧
      (∫⁻ X, nativeNoComplementPenaltyCount A hc T labels R u θ X ∂μ) =
        ∫⁻ X, noComplementPhysicalPenaltyCount T R u θ X ∂μ := by
    unfold nativeNoComplementPenaltyCount noComplementPhysicalPenaltyCount
    apply finite_sum_moment_congr μ
    intro l _
    apply finite_sum_moment_congr μ
    intro v _
    exact hGuard (0 < l + 2*v) _ (g-v) l v 0 _
  fin_cases i
  · exact ⟨(hLarge _ _).1, (hLarge _ _).2.2⟩
  · exact ⟨(hSmall 1 0 1 _).1, (hSmall 1 0 1 _).2.2⟩
  · exact ⟨(hSmall 2 1 1 _).1, (hSmall 2 1 1 _).2.2⟩
  · exact ⟨(hSmall 2 0 1 _).1, (hSmall 2 0 1 _).2.2⟩
  · exact ⟨(hSmall 2 0 2 _).1, (hSmall 2 0 2 _).2.2⟩
  · exact ⟨(hNo _).1, (hNo _).2.2⟩

end WP.V5.Stage1.DenseCuspZero
