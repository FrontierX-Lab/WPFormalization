import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.Functional

/-! Local order-zero bounds follow from a genuine smooth majorant of each
compact multiplier set. All cutoffs are built, not supplied as result fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensityLimit
open WP.External WP.V5.Local.WPSource CriticalMeanProof MeasureTheory Set Filter Real TopologicalSpace
open scoped _root_.Topology Distributions

lemma compact_multiplier_smooth_majorant (K : Set ℝ) (hK : IsCompact K) (hK1 : K⊆Ioi 1) :
    ∃ chi : MultiplierTest, (∀ x : ℝ,0≤chi x) ∧ ∀ x∈K,chi x=1 := by
  by_cases he : K.Nonempty
  · obtain ⟨a,ha,hamin⟩ := hK.exists_isMinOn he continuousOn_id
    obtain ⟨b,hb,hbmax⟩ := hK.exists_isMaxOn he continuousOn_id
    have ha1 : 1<a := hK1 ha
    have hab : a≤b := hamin hb
    obtain ⟨chi,hchi,hchi01,hone,_hzero⟩ := ActualPrefix.interval_smooth_test
      ((1+a)/2) a b (by linarith) (by linarith) hab
    refine ⟨⟨chi,hchi.1,hchi.2.1,hchi.2.2⟩,fun x => (hchi01 x).1,?_⟩
    intro x hx
    exact hone x ⟨hamin hx,hbmax hx⟩
  · refine ⟨0,fun x => by simp,?_⟩
    intro x hx
    exact (he ⟨x,hx⟩).elim

lemma positive_functional_compact_bound (L : MultiplierTest →ₗ[ℝ] ℝ)
    (hL : ∀ phi : MultiplierTest,(∀ x : ℝ,0≤phi x)→0≤L phi)
    (K : Set ℝ) (hK : IsCompact K) (hK1 : K⊆Ioi 1) :
    ∃ C : ℝ, 0≤C ∧ ∀ (phi : MultiplierTest),tsupport phi⊆K →
      ∀ F : ℝ,0≤F → (∀ x : ℝ,|phi x|≤F) → |L phi|≤C*F := by
  obtain ⟨chi,hchi,hone⟩ := compact_multiplier_smooth_majorant K hK hK1
  refine ⟨L chi,hL chi hchi,?_⟩
  intro phi hphi F hF hbound
  have hp : ∀ x : ℝ,0≤(F • chi+phi : MultiplierTest) x := by
    intro x
    by_cases hx : x∈K
    · change 0≤F*chi x+phi x
      rw [hone x hx]
      linarith [(abs_le.mp (hbound x)).1]
    · have hz : phi x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hphi h))
      change 0≤F*chi x+phi x
      rw [hz,add_zero]
      exact mul_nonneg hF (hchi x)
  have hm : ∀ x : ℝ,0≤(F • chi-phi : MultiplierTest) x := by
    intro x
    by_cases hx : x∈K
    · change 0≤F*chi x-phi x
      rw [hone x hx]
      linarith [(abs_le.mp (hbound x)).2]
    · have hz : phi x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hphi h))
      change 0≤F*chi x-phi x
      rw [hz,sub_zero]
      exact mul_nonneg hF (hchi x)
  have hLp := hL (F • chi+phi) hp
  have hLm := hL (F • chi-phi) hm
  rw [L.map_add,L.map_smul,smul_eq_mul] at hLp
  rw [L.map_sub,L.map_smul,smul_eq_mul] at hLm
  rw [abs_le]
  constructor <;> nlinarith

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource W A.bordered)
include G H A S RH B W D

/-- True source-local boundedness of the constructed actual limit functional,
including every compact multiplier support and all signed tests. -/
theorem source_multiplier_functional_locally_bounded
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump)
    (K : Set ℝ) (hK : IsCompact K) (hK1 : K⊆Ioi 1) :
    ∃ C : ℝ,0≤C ∧ ∀ phi : MultiplierTest,tsupport phi⊆K →
      ∀ F : ℝ,0≤F → (∀ x : ℝ,|phi x|≤F) →
        |multiplierValue S b gs ns phi|≤C*F := by
  obtain ⟨L,hL⟩ := source_multiplier_linear_exists G H A S RH B W D gs ns hg lam hlam hdensity hOrb b
  have hp : ∀ phi : MultiplierTest,(∀ x : ℝ,0≤phi x)→0≤L phi := by
    intro phi hphi
    rw [hL phi]
    exact multiplier_value_nonneg G H A S RH B W D gs ns hg lam hlam hdensity hOrb b phi hphi
  obtain ⟨C,hC,hbound⟩ := positive_functional_compact_bound L hp K hK hK1
  refine ⟨C,hC,?_⟩
  intro phi hphi F hF hphiF
  rw [←hL phi]
  exact hbound phi hphi F hF hphiF

/-- TYPE-clean Data/proof separation: the constructed positive linear map
is existentially quantified, with its value fixed to the ORIGINAL actual
expectation limit. No computed proof-bearing map occurs in this TYPE. -/
theorem source_positive_locally_bounded_functional_exists
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam) (b : HuangBump) :
    ∃ L : MultiplierTest →ₗ[ℝ] ℝ,
      (∀ phi : MultiplierTest,L phi=multiplierValue S b gs ns phi) ∧
      (∀ phi : MultiplierTest,(∀ x : ℝ,0≤phi x)→0≤L phi) ∧
      (∀ (K : Set ℝ),IsCompact K → K⊆Ioi 1 →
        ∃ C : ℝ,0≤C ∧ ∀ phi : MultiplierTest,tsupport phi⊆K →
          ∀ F : ℝ,0≤F → (∀ x : ℝ,|phi x|≤F) → |L phi|≤C*F) := by
  obtain ⟨L,hL⟩ := source_multiplier_linear_exists G H A S RH B W D gs ns hg lam hlam hdensity hOrb b
  refine ⟨L,hL,?_,?_⟩
  · intro phi hphi
    rw [hL phi]
    exact multiplier_value_nonneg G H A S RH B W D gs ns hg lam hlam hdensity hOrb b phi hphi
  · intro K hK hK1
    obtain ⟨C,hC,hbound⟩ := source_multiplier_functional_locally_bounded G H A S RH B W D
      gs ns hg lam hlam hdensity hOrb b K hK hK1
    refine ⟨C,hC,?_⟩
    intro phi hphi F hF hphiF
    rw [hL phi]
    exact hbound phi hphi F hF hphiF

end WP.V5.Spectral.PositiveDensityLimit
