import Papers.WP.Proof.Analysis.Painleve.FiniteContinuationStage
import Papers.WP.Proof.Analysis.Painleve.ActualDiskForwardLift

noncomputable section
namespace WP.Analysis.PainleveLineContinuation
open Set PainleveGerms PainleveGerms.SolutionGerm

def appendDisks {n : ℕ} (F : Fin n → ℂ → SolutionGerm) (D : ℂ → SolutionGerm) :
    Fin (n+1) → ℂ → SolutionGerm := Fin.snoc F D

theorem appendDisks_last {n : ℕ} (F : Fin n → ℂ → SolutionGerm) (D : ℂ → SolutionGerm) :
    appendDisks F D (Fin.last n)=D := Fin.snoc_last (α := fun _ => ℂ → SolutionGerm) D F

theorem appendDisks_castSucc {n : ℕ} (F : Fin n → ℂ → SolutionGerm) (D : ℂ → SolutionGerm) (i : Fin n) :
    appendDisks F D i.castSucc=F i := Fin.snoc_castSucc (α := fun _ => ℂ → SolutionGerm) D F i

/-- Literal append of one actual returning disk and its forward line segment.
The new stage retains every old germ and all old disk sections. Only the
returning endpoint is required regular inside the new meromorphic segment. -/
theorem FiniteStage.append_actual_disk {g : SolutionGerm} {d : ℂ} {L s x : ℝ} {n : ℕ}
    (S : FiniteStage g d L s n) (hs : 0<s) (hd : ‖d‖=1)
    (hx : S.endpoint<x) (hxL : x≤L) (hmargin : 3*s≤x)
    (Γ : ℝ → SolutionGerm) (hinit : Γ 0=g) (hcont : ContinuousOn Γ (Icc 0 x))
    (hbase : ∀ t∈Icc 0 x, (Γ t).point=g.point+(t : ℂ)*d)
    (hkeep : ∀ t≤S.endpoint, Γ t=S.lift t)
    (hnew : ∀ t∈Icc S.endpoint x, Regular (Γ t) ∧ ‖value (Γ t)‖≤(s^2)⁻¹)
    (D : ℂ → SolutionGerm)
    (hDcont : ContinuousOn D (Metric.ball (g.point+(x : ℂ)*d) (4*s)))
    (hDpoint : ∀ z∈Metric.ball (g.point+(x : ℂ)*d) (4*s), (D z).point=z)
    (hDanchor : Γ x=D (g.point+(x : ℂ)*d))
    (hDcircle : ∀ z, dist z (g.point+(x : ℂ)*d)=3*s →
      Regular (D z) ∧ ‖value (D z)‖<(s^2)⁻¹) :
    Nonempty (FiniteStage g d L s (n+1)) := by
  let Λ : ℝ → SolutionGerm := fun t => D ((g.point+(x : ℂ)*d)+(t : ℂ)*d)
  have hjoin : Γ x=Λ 0 := by simpa only [Λ,Complex.ofReal_zero,zero_mul,add_zero] using hDanchor
  have hΛ := actual_disk_forward_lift hd (by linarith : 3*s<4*s) hDcont hDpoint
  have hΛend := actual_disk_forward_endpoint hd (by positivity : 0≤3*s) hDcircle
  let Γ' := appendLineLift x Γ Λ
  have hΓ'left : ∀ t≤x, Γ' t=Γ t := fun _ ht => appendLineLift_left _ _ _ ht
  have hΓ'last : Γ' (x+3*s)=Λ (3*s) := appendLineLift_right hjoin (by positivity)
  have hcenter_old : ∀ i, S.center i≤S.endpoint := by
    intro i
    linarith [S.disks_before_endpoint i]
  refine ⟨{
    endpoint := x+3*s
    endpoint_nonneg := by linarith [S.endpoint_nonneg]
    lift := Γ'
    initial := by rw [hΓ'left 0 (by linarith [S.endpoint_nonneg]),hinit]
    continuous := appendLineLift_continuousOn hcont hΛ.1 hjoin
    base := fun t ht => appendLineLift_point hbase hΛ.2 ht
    center := appendCenters S.center x
    center_mem := ?_
    first_margin := snoc_centers_first S.first_margin hmargin
    spacing := snoc_centers_spacing S.spacing S.disks_before_endpoint hx
    disks_before_endpoint := ?_
    disk := appendDisks S.disk D
    disk_continuous := ?_
    disk_base := ?_
    disk_anchor := ?_
    disk_circle := ?_
    good_line := ?_
    endpoint_regular := by rw [hΓ'last]; exact hΛend.1
    endpoint_small := by rw [hΓ'last]; exact hΛend.2
  }⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [appendCenters_last]
      exact ⟨by linarith [S.endpoint_nonneg],hxL⟩
    · rw [appendCenters_castSucc]
      exact S.center_mem j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [appendCenters_last]
    · rw [appendCenters_castSucc]
      linarith [S.disks_before_endpoint j]
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [appendCenters_last,appendDisks_last]
      exact hDcont
    · rw [appendCenters_castSucc,appendDisks_castSucc]
      exact S.disk_continuous j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [appendCenters_last,appendDisks_last]
      exact hDpoint
    · rw [appendCenters_castSucc,appendDisks_castSucc]
      exact S.disk_base j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [appendCenters_last,appendDisks_last,hΓ'left x le_rfl]
      exact hDanchor
    · rw [appendCenters_castSucc,appendDisks_castSucc,
        hΓ'left _ ((hcenter_old j).trans hx.le),hkeep _ (hcenter_old j)]
      exact S.disk_anchor j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [appendCenters_last,appendDisks_last]
      exact hDcircle
    · rw [appendCenters_castSucc,appendDisks_castSucc]
      exact S.disk_circle j
  · intro t ht havoid
    by_cases htx : t≤x
    · rw [hΓ'left t htx]
      by_cases htq : t≤S.endpoint
      · rw [hkeep t htq]
        apply S.good_line t ⟨ht.1,htq⟩
        intro i
        simpa only [appendCenters_castSucc] using havoid i.castSucc
      · exact hnew t ⟨by linarith,htx⟩
    · change Regular (appendLineLift x Γ Λ t) ∧ ‖value (appendLineLift x Γ Λ t)‖≤(s^2)⁻¹
      rw [appendLineLift,ite_eq_right htx]
      have hepoint : (g.point+(x : ℂ)*d)+((t-x : ℝ) : ℂ)*d=g.point+(t : ℂ)*d := by
        rw [Complex.ofReal_sub]
        ring
      change Regular (D ((g.point+(x : ℂ)*d)+((t-x : ℝ) : ℂ)*d)) ∧
        ‖value (D ((g.point+(x : ℂ)*d)+((t-x : ℝ) : ℂ)*d))‖≤(s^2)⁻¹
      rw [hepoint]
      have hav := havoid (Fin.last n)
      rw [appendCenters_last,unit_line_dist _ hd,abs_of_nonneg (by linarith : 0≤t-x)] at hav
      have he : dist (g.point+(t : ℂ)*d) (g.point+(x : ℂ)*d)=3*s := by
        rw [unit_line_dist _ hd,abs_of_nonneg (by linarith : 0≤t-x)]
        linarith [ht.2]
      exact ⟨(hDcircle _ he).1,(hDcircle _ he).2.le⟩

end WP.Analysis.PainleveLineContinuation
