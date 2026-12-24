import Papers.WP.Proof.Local.GreenRegularExhaustion
import Papers.WP.Proof.Local.GreenSmoothKernels
import Papers.WP.Proof.Local.GreenQuotientUnit

/-! A smooth connected Green exhaustion on the original infinite-area
quotient, obtained by taking regular positive levels tending to zero. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "Q₁" => OrbitSurface Γ
local notation "π₁" => OrbitSurface.projection Γ

theorem smooth_green_exhaustion (a : ℍ) (hInf : OrbitSurface.area Γ univ = ⊤) :
    let o := π₁ a
    ∃ (D : ℕ → Set Q₁) (w : ℕ → Q₁ → ℝ),
      (∀ n, IsOpen (D n) ∧ IsConnected (D n) ∧ IsCompact (closure (D n)) ∧ o ∈ D n ∧
        (frontier (D n)).Nonempty ∧ HasNativeSmoothBoundary Γ (D n)) ∧
      (∀ n, closure (D n) ⊆ D (n+1)) ∧ (⋃ n, D n) = univ ∧
      (∀ n, w n o = 0) ∧ (∀ n q, q ∉ D n → w n q = 0) ∧
      (∀ n, ContinuousOn (w n) (closure (D n) \ {o})) ∧
      (∀ n q, q ∈ frontier (D n) → w n q = 0) ∧
      (∃ hH : ∀ n (z : ℍ), π₁ z ∈ D n \ {o} → HarmonicAt (realComplexLift Γ (w n)) (z : ℂ),
        ∀ n, HasGreenUnitSource Γ (D n) o (w n) (hH n)) ∧
      (∀ n, ∃ B : ℝ, ∀ᶠ q in 𝓝[≠] o, |w n q - actualGreenLogPole Γ o q| ≤ B) ∧
      (∀ n, Tendsto (w n) (𝓝[≠] o) atTop) ∧
      (∀ n q, q ∈ D n \ {o} → 0 < w n q) ∧ ∀ q, Monotone (fun n => w n q) := by
  intro o
  obtain ⟨U,u,hU,hN,hCov,hv,he,hc,hb,hh,hn,hp,_,hm⟩ := normalized_green_exhaustion Γ a hInf
  obtain ⟨t,ht,hd,ht₀⟩ := regular_green_level_selection Γ o U u (fun n => (hU n).1) hh
  let D := fun n => positiveGreenSuperlevel (U n) o (u n) (t n)
  let w := fun n q => max (u n q - t n) 0
  have hs (n : ℕ) := regular_green_subdomain Γ (U n) (hU n).1 (hU n).2.1 (hU n).2.2.1
    o (hU n).2.2.2 (u n) (hc n) (hb n) (hp n) (hh n) (hn n) (t n) (ht n).1 (ht n).2
  have hD n := (hs n).1
  have hH n := (hs n).2.2.2.2.1
  have hR n := (hs n).2.2.2.2.2
  have hW (n : ℕ) : w n o = 0 := by
    dsimp only [w]
    rw [hv, max_eq_right (sub_nonpos.mpr (ht n).1.le)]
  have hT (n : ℕ) : o ∈ D n := (hD n).2.2.2.1
  have hNest (n : ℕ) : closure (D n) ⊆ D (n+1) := by
    intro q hq
    obtain ⟨hqU,hq'⟩ := (hs n).2.1 q hq
    refine ⟨hN n (subset_closure hqU), hq'.imp_right fun h => ?_⟩
    exact (hd n).trans_le (h.trans (hm q (Nat.le_succ n)))
  refine ⟨D,w,?_,hNest,?_,hW,?_,fun n => (hs n).2.2.1,fun n => (hs n).2.2.2.1,
    ⟨hH,fun n => green_unit_source_of_log_bound Γ (D n) (hD n).1 o (hT n)
      (w n) (hH n) (hR n)⟩,hR,
    fun n => actual_green_field_tendsto_of_normalized_pole Γ o (w n) (hR n),?_,?_⟩
  · let : ConnectedSpace Q₁ :=
      (OrbitSurface.projection_surjective Γ).connectedSpace (OrbitSurface.continuous_projection Γ)
    intro n
    refine ⟨(hD n).1, (hD n).2.1, (hD n).2.2.1, hT n, ?_, (hD n).2.2.2.2⟩
    apply nonempty_frontier_iff.mpr
    refine ⟨⟨o,hT n⟩, ?_⟩
    intro h
    have hFin := (hD n).2.2.1.measure_lt_top (μ := OrbitSurface.area Γ)
    change OrbitSurface.area Γ (closure (D n)) < ⊤ at hFin
    rw [h, closure_univ, hInf] at hFin
    exact lt_irrefl _ hFin
  · apply eq_univ_of_forall
    intro q
    by_cases ho : q = o
    · exact mem_iUnion.mpr ⟨0, ho.symm ▸ hT 0⟩
    obtain ⟨m,hqm⟩ := mem_iUnion.mp (show q ∈ ⋃ n, U n by rw [hCov]; exact mem_univ _)
    have hpos := actual_dirichlet_green_pos Γ (U m) (hU m).1 (hU m).2.1 (hU m).2.2.1 o
      (hU m).2.2.2 (u m) (hc m) (hb m) (hp m) (hh m) q ⟨hqm,ho⟩
    have hsub : Monotone U := monotone_nat_of_le_succ fun n => subset_closure.trans (hN n)
    obtain ⟨n,htn,hmn⟩ := ((ht₀.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop m)).exists
    exact mem_iUnion.mpr ⟨n, hsub hmn hqm, Or.inr (htn.trans_le (hm q hmn))⟩
  · intro n q hq
    apply max_eq_right
    apply sub_nonpos.mpr
    by_cases h : q ∈ U n
    · exact le_of_not_gt fun hg => hq ⟨h, Or.inr hg⟩
    · rw [he n q h]
      exact (ht n).1.le
  · intro n q hq
    exact lt_max_of_lt_left (sub_pos.mpr (hq.1.2.resolve_left hq.2))
  · intro q
    exact monotone_nat_of_le_succ fun n =>
      max_le_max (sub_le_sub (hm q (Nat.le_succ n)) (hd n).le) le_rfl

end WP.V5.Local.ConformalWitness.AnchoredHull
