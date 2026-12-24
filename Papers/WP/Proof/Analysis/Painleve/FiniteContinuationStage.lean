import Papers.WP.Proof.Analysis.Painleve.TotalDiskEnergy
import Papers.WP.Proof.Analysis.Painleve.ThresholdCenters
import Papers.WP.Proof.Analysis.Painleve.ActualLineConcatenation
import Papers.WP.Proof.Analysis.Painleve.OriginalFirstHitLift
import Papers.WP.Proof.Analysis.Painleve.InitialBoundedSection

noncomputable section
namespace WP.Analysis.PainleveLineContinuation
open Set PainleveGerms PainleveGerms.SolutionGerm

/-- Data already constructed after finitely many genuine threshold hits.
No energy bound or future continuation is stored: both must be proved. -/
structure FiniteStage (g : SolutionGerm) (d : ℂ) (L s : ℝ) (n : ℕ) where
  endpoint : ℝ
  endpoint_nonneg : 0≤endpoint
  lift : ℝ → SolutionGerm
  initial : lift 0=g
  continuous : ContinuousOn lift (Icc 0 endpoint)
  base : ∀ t∈Icc 0 endpoint, (lift t).point=g.point+(t : ℂ)*d
  center : Fin n → ℝ
  center_mem : ∀ i, center i∈Icc 0 L
  first_margin : ∀ hn : 0<n, 3*s≤center ⟨0,hn⟩
  spacing : ∀ (i : ℕ) (hi : i+1<n), 3*s<center ⟨i+1,hi⟩-center ⟨i,by omega⟩
  disks_before_endpoint : ∀ i, center i+3*s≤endpoint
  disk : Fin n → ℂ → SolutionGerm
  disk_continuous : ∀ i, ContinuousOn (disk i) (Metric.ball (g.point+(center i : ℂ)*d) (4*s))
  disk_base : ∀ i z, z∈Metric.ball (g.point+(center i : ℂ)*d) (4*s) → (disk i z).point=z
  disk_anchor : ∀ i, lift (center i)=disk i (g.point+(center i : ℂ)*d)
  disk_circle : ∀ i z, dist z (g.point+(center i : ℂ)*d)=3*s →
    Regular (disk i z) ∧ ‖value (disk i z)‖<(s^2)⁻¹
  good_line : ∀ t∈Icc 0 endpoint,
    (∀ i, 3*s≤dist (g.point+(t : ℂ)*d) (g.point+(center i : ℂ)*d)) →
    Regular (lift t) ∧ ‖value (lift t)‖≤(s^2)⁻¹
  endpoint_regular : Regular (lift endpoint)
  endpoint_small : ‖value (lift endpoint)‖<(s^2)⁻¹

/-- A stage has a genuine derived energy bound, using the actual finite detour. -/
theorem FiniteStage.energy_bound {g : SolutionGerm} {d : ℂ} {L s : ℝ} {n : ℕ}
    (S : FiniteStage g d L s n) (hs : 0<s) (hd : ‖d‖=1) :
    ‖energyValue (S.lift S.endpoint)‖≤‖energyValue g‖+12*(s^2)⁻¹*Real.pi*S.endpoint := by
  have hcenters : ∀ i, S.center i∈Icc 0 S.endpoint := by
    intro i
    exact ⟨(S.center_mem i).1,by linarith [S.disks_before_endpoint i]⟩
  have he := actual_line_energy_bound_of_total_disks (by positivity : 0<3*s)
    (by linarith : 3*s<4*s) S.endpoint_nonneg (by positivity : 0≤(s^2)⁻¹) hd
    (threshold_centers_monotone (by positivity) S.spacing) hcenters S.first_margin S.spacing
    S.disks_before_endpoint S.disk S.disk_continuous S.disk_base S.continuous S.base S.disk_anchor
    (fun i z hz => ⟨(S.disk_circle i z hz).1,(S.disk_circle i z hz).2.le⟩) S.good_line
  rw [S.initial] at he
  have htri := norm_le_norm_add_norm_sub (energyValue g) (energyValue (S.lift S.endpoint))
  rw [norm_sub_rev] at htri
  linarith

theorem FiniteStage.count_bound {g : SolutionGerm} {d : ℂ} {L s : ℝ} {n : ℕ}
    (S : FiniteStage g d L s n) (hL : 0≤L) : (n : ℝ)*(3*s)≤L :=
  threshold_centers_count_bound S.first_margin (fun i hi => (S.spacing i hi).le)
    (fun i => (S.center_mem i).2) hL

/-- The initial stage is explicitly the original germ at the zero-length line. -/
def initialStage (g : SolutionGerm) (d : ℂ) (L s : ℝ) (hg : Regular g)
    (hsmall : ‖value g‖<(s^2)⁻¹) : FiniteStage g d L s 0 where
  endpoint := 0
  endpoint_nonneg := le_rfl
  lift := fun _ => g
  initial := rfl
  continuous := continuous_const.continuousOn
  base := by intro t ht; have ht0 : t=0 := le_antisymm ht.2 ht.1; simp only [ht0,Complex.ofReal_zero,zero_mul,add_zero]
  center := fun i => Fin.elim0 i
  center_mem := fun i => Fin.elim0 i
  first_margin := by omega
  spacing := by intro i hi; omega
  disks_before_endpoint := fun i => Fin.elim0 i
  disk := fun i => Fin.elim0 i
  disk_continuous := fun i => Fin.elim0 i
  disk_base := fun i => Fin.elim0 i
  disk_anchor := fun i => Fin.elim0 i
  disk_circle := fun i => Fin.elim0 i
  good_line := fun _ _ _ => ⟨hg,hsmall.le⟩
  endpoint_regular := hg
  endpoint_small := hsmall

/-- A constructed stage reaching beyond the goal immediately supplies the
whole requested actual line lift by restriction, even if its endpoint is a pole. -/
theorem FiniteStage.line_lift_of_reached {g : SolutionGerm} {d : ℂ} {L s : ℝ} {n : ℕ}
    (S : FiniteStage g d L s n) (hreach : L≤S.endpoint) :
    ∃ Γ : ℝ → SolutionGerm, Γ 0=g ∧ ContinuousOn Γ (Icc 0 L) ∧
      ∀ t∈Icc 0 L, (Γ t).point=g.point+(t : ℂ)*d := by
  refine ⟨S.lift,S.initial,S.continuous.mono (Icc_subset_Icc_right hreach),?_⟩
  intro t ht
  exact S.base t ⟨ht.1,ht.2.trans hreach⟩

end WP.Analysis.PainleveLineContinuation
