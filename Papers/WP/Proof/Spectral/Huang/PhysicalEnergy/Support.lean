import Papers.WP.Proof.Spectral.Huang.PhysicalEnergy.Coordinate
import Papers.WP.Proof.Spectral.Huang.PositiveDensitySequence.Sequence

/-! The actual multiplier limit is supported in (1,a], without dropping
the possible endpoint atom at a. This is proved from actual statistics. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PhysicalEnergy
open WP.External WP.V5.Task2.CriticalMoving CriticalCountProof CriticalMeanProof
open PositiveDensityLimit PositiveDensityRadon MeasureTheory Set Filter TopologicalSpace
open scoped _root_.Topology

lemma multiplier_le_upper (b : HuangBump) (E : ℝ) (hE : 0≤E) (hE4 : E≤1/4) :
    exceptionalMultiplier b E≤huangMultiplierA b := by
  have h := (multiplier_strictAntiOn b).antitoneOn (show (0 : ℝ)≤1/4 by norm_num) hE4 hE
  simpa only [multiplier_zero] using h

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (S : SpectralGeometry H)

lemma actual_upper_cutoff_statistic_zero (b : HuangBump) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ,x≤huangMultiplierA b → f x=0) : exceptionalStatistic S b X f=0 := by
  unfold exceptionalStatistic
  apply (tsum_congr (g := fun _ : ℕ => (0 : ℝ)) ?_).trans tsum_zero
  intro j
  unfold exceptionalTerm
  cases S.positiveEigenvalue X j with
  | none => rfl
  | some E =>
      change (if 0<E ∧ E<1/4 then f (exceptionalMultiplier b E) else 0)=0
      split_ifs with hE
      · exact hf _ (multiplier_le_upper b E hE.1.le hE.2.le)
      · rfl

lemma actual_upper_cutoff_value_zero (b : HuangBump) (gs ns : ℕ → ℕ) (phi : MultiplierTest)
    (hphi : ∀ x : ℝ,x≤huangMultiplierA b → phi x=0) :
    multiplierValue S b gs ns phi=0 := by
  unfold multiplierValue
  have he : (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      exceptionalStatistic S b X phi/(gs i : ℝ) ∂wpProbability G (gs i) (ns i))=(fun _ : ℕ => (0 : ℝ)) := by
    funext i
    simp only [actual_upper_cutoff_statistic_zero S b _ phi hphi,zero_div,integral_zero]
  rw [he]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).limUnder_eq

lemma represented_compact_upper_mass_zero (b : HuangBump) (gs ns : ℕ → ℕ)
    (mu : Measure AboveOne) [IsLocallyFiniteMeasure mu]
    (hTests : ∀ phi : MultiplierTest,(∫ x : AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi)
    (K : Set AboveOne) (hK : IsCompact K) (hKa : ∀ x∈K,huangMultiplierA b<x.val) : mu K=0 := by
  by_cases hne : K.Nonempty
  · let Kreal : Set ℝ := Subtype.val '' K
    have hkreal : IsCompact Kreal := hK.image continuous_subtype_val
    obtain ⟨l,hl,hmin⟩ := hkreal.exists_isMinOn (hne.image Subtype.val) continuousOn_id
    obtain ⟨u,_hu,hmax⟩ := hkreal.exists_isMaxOn (hne.image Subtype.val) continuousOn_id
    have hal : huangMultiplierA b<l := by obtain ⟨x,hx,rfl⟩ := hl;exact hKa x hx
    have hlu : l≤u := hmin _hu
    let q := (huangMultiplierA b+l)/2
    have hq : 1<q := by dsimp only [q];linarith [bump_multiplier_gt_one b]
    have hql : q<l := by dsimp only [q];linarith
    have haq : huangMultiplierA b≤q := by dsimp only [q];linarith
    obtain ⟨f,hf,hf01,hone,hzero⟩ := ActualPrefix.interval_smooth_test q l u hq hql hlu
    let phi : MultiplierTest := ⟨f,hf.1,hf.2.1,hf.2.2⟩
    have hphi : ∀ x : ℝ,x≤huangMultiplierA b → phi x=0 := fun x hx => hzero x (hx.trans haq)
    have hi := (smoothRestriction phi).continuous.integrable_of_hasCompactSupport
      (μ:=mu) (smoothRestriction phi).hasCompactSupport
    have hz : (∫ x : AboveOne,phi x ∂mu)=0 := (hTests phi).trans (actual_upper_cutoff_value_zero S b gs ns phi hphi)
    have hae : ∀ᵐ x : AboveOne ∂mu,phi x=0 :=
      (integral_eq_zero_iff_of_nonneg (fun x : AboveOne => (hf01 x).1) hi).mp hz
    have hnul : mu {x : AboveOne | phi x≠0}=0 := ae_iff.mp hae
    apply measure_mono_null _ hnul
    intro x hx
    have hxreal : x.val∈Kreal := ⟨x,hx,rfl⟩
    have hxone : phi x=1 := hone x ⟨hmin hxreal,hmax hxreal⟩
    change phi x≠0
    rw [hxone]
    norm_num
  · rw [not_nonempty_iff_eq_empty.mp hne,measure_empty]

/-- No atom at a is removed: the proved zero set is STRICTLY above a. -/
theorem represented_multiplier_supported_upper (b : HuangBump) (gs ns : ℕ → ℕ)
    (mu : Measure AboveOne) [IsLocallyFiniteMeasure mu]
    (hTests : ∀ phi : MultiplierTest,(∫ x : AboveOne,phi x ∂mu)=multiplierValue S b gs ns phi) :
    mu {x : AboveOne | huangMultiplierA b<x.val}=0 := by
  let U : Set AboveOne := {x | huangMultiplierA b<x.val}
  have hU : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
  let : LocallyCompactSpace AboveOne := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K := fun i : ℕ => Subtype.val '' compactCovering U i
  have hzero : ∀ i : ℕ,mu (K i)=0 := by
    intro i
    apply represented_compact_upper_mass_zero S b gs ns mu hTests
    · exact (isCompact_compactCovering U i).image continuous_subtype_val
    · rintro x ⟨y,_hy,rfl⟩
      exact y.property
  have hcover : (⋃ i,K i)=U := by
    rw [show (⋃ i,K i)=Subtype.val '' (⋃ i,compactCovering U i) from image_iUnion.symm,
      iUnion_compactCovering,image_univ,Subtype.range_coe]
  change mu U=0
  rw [←hcover]
  exact measure_iUnion_null hzero

end WP.V5.Spectral.PhysicalEnergy
