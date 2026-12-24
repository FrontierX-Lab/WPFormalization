import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPeriodicPlacement
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.Order.ToIntervalMod
import Math.Analysis.SmoothPolygonArcFamily
import Math.Analysis.RelativeSmoothPolygonArc
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Papers.WP.Proof.Topology.PlanarPolygonRailPlacement
import Math.Analysis.AnchoredSecantArc
import Papers.WP.Proof.Topology.PlanarRegularRailReturn
import Math.Analysis.StablePolygonVertexMotion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section CleanJordanDiskCompactClosure

/-! A smaller clean charted cap leaves room to restore the old
stationary arc outside the closed moving sheet. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open Metric Set

namespace WP.Spectral.RelativeGeodesic

/-- Keep the entire compact closure of the slightly larger charted
open disk in the given allowed sheet. -/
theorem exists_clean_charted_disk_compact_closure
    {Y P : Type*} [TopologicalSpace Y] [T2Space Y] [MetricSpace P] [ProperSpace P]
    (e : ℂ ≃ₜ Y) (c : Y ≃ₜ P) (K V : Set Y) (hV : IsOpen V)
    (hK : e '' closedBall (0 : ℂ) 1 = K) (hKV : K ⊆ V) :
    ∃ U : Set Y, IsOpen U ∧ K ⊆ U ∧ IsCompact (closure U) ∧ closure U ⊆ V ∧
      IsPreconnected (c '' U)ᶜ ∧ ¬ Bornology.IsBounded (c '' U)ᶜ := by
  have hIn : closedBall (0 : ℂ) 1 ⊆ e ⁻¹' V := by
    intro x hx
    have h : e x ∈ K := hK ▸ mem_image_of_mem e hx
    exact hKV h
  obtain ⟨ε,hε,hThick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hV.preimage e.continuous) hIn
  rw [thickening_closedBall hε zero_le_one] at hThick
  let r := ε/2+1
  let O := e '' ball (0 : ℂ) r
  have hr : 0<r := by dsimp [r]; positivity
  have hKO : K ⊆ O := by
    rw [←hK]
    apply image_mono
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [r]; linarith))
  have hCO : closure O = e '' closedBall (0 : ℂ) r := by
    rw [←closure_ball (0 : ℂ) hr.ne']
    exact (e.image_closure _).symm
  have hOC : IsCompact (closure O) := hCO.symm ▸ (isCompact_closedBall _ _).image e.continuous
  have hOV : closure O ⊆ V := by
    rw [hCO]
    rintro _ ⟨x,hx,rfl⟩
    apply hThick
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [r]; linarith))
  obtain ⟨U,hU,hKU,hUO,hExt,hUnbounded⟩ := exists_clean_charted_disk_neighborhood
    e c K O (e.isOpenMap _ isOpen_ball) hK hKO
  have hcl := closure_mono hUO
  exact ⟨U,hU,hKU,hOC.of_isClosed_subset isClosed_closure hcl,hcl.trans hOV,hExt,hUnbounded⟩


end WP.Spectral.RelativeGeodesic

end CleanJordanDiskCompactClosure

noncomputable section CleanCapNestedTimeWindows

/-! The original compact cap gives a narrow activity window and a
strictly larger tracking window, both on the same parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Function Metric Set

namespace WP.Spectral.RelativeGeodesic

theorem map_Icc_remains_in_open_on_small_padding
    {Y : Type*} [TopologicalSpace Y] (q : ℝ → Y) (hq : Continuous q)
    {a b : ℝ} (hab : a≤b) {U : Set Y} (hU : IsOpen U) (hIn : q '' Icc a b ⊆ U) :
    ∃ ε > (0 : ℝ), ∀ η ∈ Ioo 0 ε, q '' Icc (a-η) (b+η) ⊆ U := by
  have hIn' : Icc a b ⊆ q ⁻¹' U := fun _ hx => hIn (mem_image_of_mem q hx)
  obtain ⟨ε,hε,hThick⟩ := isCompact_Icc.exists_thickening_subset_open (hU.preimage hq) hIn'
  rw [Real.Icc_eq_closedBall,thickening_closedBall hε (by linarith : 0≤(b-a)/2)] at hThick
  refine ⟨ε,hε,fun η hη => ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply hThick
  rw [mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith [hx.1,hη.2],by linarith [hx.2,hη.2]⟩

/-- Choose the original wider tracking interval first. Removing its
remote complementary part from the cap's allowed sheet leaves open
room for a smaller charted disk and narrower active time interval. -/
theorem exists_nested_clean_cap_sheets_and_original_time_windows
    {Y Z P : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    [MetricSpace P] [ProperSpace P]
    (π : Y → Z) (hπ : Continuous π) (q : ℝ → Y) (hq : Continuous q)
    (e : ℂ ≃ₜ Y) (c : Y ≃ₜ P) (K V : Set Y) (hV : IsOpen V)
    (hK : e '' closedBall (0 : ℂ) 1 = K) (hKV : K ⊆ V)
    {u v ε₀ : ℝ} (huv : u<v) (hShort : v<u+1) (hε₀ : 0<ε₀) (hQ : q '' Icc u v ⊆ K)
    (hRemote : ∀ A B, A<u → v<B → B<A+1 →
      Disjoint (π '' K) ((π ∘ q) '' Icc B (A+1))) :
    ∃ (a b A B : ℝ) (W : Set Y),
      u-ε₀<A ∧ B<v+ε₀ ∧ A<a ∧ a<u ∧ v<b ∧ b<B ∧ B<A+1 ∧
      IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧
      q '' Icc A B ⊆ V ∧ q '' Icc a b ⊆ W ∧
      Disjoint (π '' W) ((π ∘ q) '' Icc B (A+1)) ∧
      IsPreconnected (c '' W)ᶜ ∧ ¬ Bornology.IsBounded (c '' W)ᶜ := by
  obtain ⟨ε,hε,hWide⟩ := map_Icc_remains_in_open_on_small_padding q hq huv.le hV (hQ.trans hKV)
  let δ := min (ε/2) (min ((u+1-v)/4) (ε₀/2))
  have hδ : 0<δ := lt_min (half_pos hε) (lt_min (by linarith) (half_pos hε₀))
  have hδBudget : δ<ε₀ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₀)
  have hδ₀ : δ<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let A := u-δ
  let B := v+δ
  have hAu : A<u := sub_lt_self _ hδ
  have hvB : v<B := lt_add_of_pos_right _ hδ
  have hAB : B<A+1 := by
    have hd : δ≤(u+1-v)/4 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [A,B]
    linarith
  let forbidden := (π ∘ q) '' Icc B (A+1)
  have hClosed : IsClosed forbidden := (isCompact_Icc.image (hπ.comp hq)).isClosed
  let allowed := V ∩ π ⁻¹' forbiddenᶜ
  have hAllowed : IsOpen allowed := hV.inter (hClosed.isOpen_compl.preimage hπ)
  have hKAllowed : K ⊆ allowed := by
    intro x hx
    refine ⟨hKV hx,?_⟩
    exact disjoint_left.mp (hRemote A B hAu hvB hAB) (mem_image_of_mem π hx)
  obtain ⟨W,hW,hKW,hWA,hExt,hUnbounded⟩ :=
    exists_clean_charted_disk_neighborhood e c K allowed hAllowed hK hKAllowed
  obtain ⟨ε',hε',hNarrow⟩ := map_Icc_remains_in_open_on_small_padding q hq huv.le hW (hQ.trans hKW)
  let δ' := min (ε'/2) (δ/2)
  have hδ' : 0<δ' := lt_min (half_pos hε') (half_pos hδ)
  have hδ'₀ : δ'<ε' := (min_le_left _ _).trans_lt (half_lt_self hε')
  have hδ'δ : δ'<δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨u-δ',v+δ',A,B,W,by dsimp [A]; linarith,by dsimp [B]; linarith,?_,sub_lt_self _ hδ',lt_add_of_pos_right _ hδ',?_,hAB,
    hW,hKW,hWA.trans inter_subset_left,hWide δ ⟨hδ,hδ₀⟩,hNarrow δ' ⟨hδ',hδ'₀⟩,?_,hExt,hUnbounded⟩
  · dsimp [A]; linarith
  · dsimp [B]; linarith
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (hWA hx).2


end WP.Spectral.RelativeGeodesic

end CleanCapNestedTimeWindows

noncomputable section CleanCapSeparatedCollars

/-! The changing core and restored tails can be separated before the
timed polygon and its relative smoothing are chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

open Function Metric Set

namespace WP.Spectral.RelativeGeodesic

/-- A closed moving sheet excludes both restoration collars of the
literal old arc. The larger active sheet and tracking interval retain
the original remote-complement disjointness needed for periodic count. -/
theorem exists_separated_clean_cap_sheets_and_original_time_windows
    {Y Z P : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]
    [MetricSpace P] [ProperSpace P]
    (π : Y → Z) (hπ : Continuous π) (q : ℝ → Y) (hq : Continuous q)
    (hPer : Periodic (π ∘ q) 1)
    (e : ℂ ≃ₜ Y) (z : Y ≃ₜ P) (K V : Set Y) (hV : IsOpen V)
    (hK : e '' closedBall (0 : ℂ) 1 = K) (hKV : K ⊆ V)
    {u v ε₀ : ℝ} (huv : u<v) (hShort : v<u+1) (hε₀ : 0<ε₀) (hQ : q '' Icc u v ⊆ K)
    (hRemote : ∀ A B, A<u → v<B → B<A+1 →
      Disjoint (π '' K) ((π ∘ q) '' Icc B (A+1))) :
    ∃ (A a l c d r b B : ℝ) (W D : Set Y),
      u-ε₀<A ∧ B<v+ε₀ ∧ A<a ∧ a<l ∧ l<c ∧ c<u ∧ v<d ∧ d<r ∧ r<b ∧ b<B ∧ B<A+1 ∧
      IsOpen W ∧ IsOpen D ∧ K ⊆ D ∧ closure D ⊆ W ∧ W ⊆ V ∧
      q '' Icc A B ⊆ V ∧ q '' Icc a b ⊆ W ∧ q '' Icc c d ⊆ D ∧
      q '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ ∧
      Disjoint (π '' W) ((π ∘ q) '' Icc B (A+1)) ∧
      IsPreconnected (z '' D)ᶜ ∧ ¬ Bornology.IsBounded (z '' D)ᶜ := by
  obtain ⟨a,b,A,B,W,hBudgetA,hBudgetB,hAa,hau,hvb,hbB,hShort',hW,hKW,hWV,hWide,hNarrow,hOff,_,_⟩ :=
    exists_nested_clean_cap_sheets_and_original_time_windows π hπ q hq e z K V hV hK hKV
      huv hShort hε₀ hQ hRemote
  let l := (a+u)/2
  let r := (v+b)/2
  have hal : a<l := by dsimp [l]; linarith
  have hlu : l<u := by dsimp [l]; linarith
  have hvr : v<r := by dsimp [r]; linarith
  have hrb : r<b := by dsimp [r]; linarith
  have hrl : r<l+1 := by linarith
  let forbidden := (π ∘ q) '' Icc r (l+1)
  have hClosed : IsClosed forbidden := (isCompact_Icc.image (hπ.comp hq)).isClosed
  let allowed := W ∩ π ⁻¹' forbiddenᶜ
  have hAllowed : IsOpen allowed := hW.inter (hClosed.isOpen_compl.preimage hπ)
  have hKAllowed : K ⊆ allowed := by
    intro x hx
    exact ⟨hKW hx,disjoint_left.mp (hRemote l r hlu hvr hrl) (mem_image_of_mem π hx)⟩
  obtain ⟨D,hD,hKD,_,hDAllowed,hDext,hDunb⟩ := exists_clean_charted_disk_compact_closure
    e z K allowed hAllowed hK hKAllowed
  obtain ⟨ε,hε,hTracked⟩ := map_Icc_remains_in_open_on_small_padding
    q hq huv.le hD (hQ.trans hKD)
  let δ := min (ε/2) (min ((u-l)/2) ((r-v)/2))
  have hδ : 0<δ := lt_min (half_pos hε)
    (lt_min (half_pos (sub_pos.mpr hlu)) (half_pos (sub_pos.mpr hvr)))
  have hδε : δ<ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδl : δ≤(u-l)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ≤(r-v)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨A,a,l,u-δ,v+δ,r,b,B,W,D,hBudgetA,hBudgetB,hAa,hal,?_,sub_lt_self _ hδ,lt_add_of_pos_right _ hδ,?_,hrb,hbB,
    hShort',hW,hD,hKD,hDAllowed.trans inter_subset_left,hWV,hWide,hNarrow,hTracked δ ⟨hδ,hδε⟩,
    ?_,hOff,hDext,hDunb⟩
  · linarith
  · linarith
  · rintro _ ⟨x,hx,rfl⟩
    intro hDq
    have hNot : π (q x) ∉ forbidden := (hDAllowed hDq).2
    by_cases hxr : r≤x
    · exact hNot (mem_image_of_mem (π ∘ q) ⟨hxr,by linarith [hx.1.2]⟩)
    have hxl : x≤l := le_of_not_gt (fun h => hx.2 ⟨h,lt_of_not_ge hxr⟩)
    apply hNot
    change (π ∘ q) x ∈ forbidden
    rw [←hPer x]
    exact mem_image_of_mem (π ∘ q) ⟨by linarith [hx.1.1],by linarith⟩


end WP.Spectral.RelativeGeodesic

end CleanCapSeparatedCollars

noncomputable section SmoothEmbeddedPolygonFamilyWithLocality

/-! A compact family of genuine embedded polygon arcs has one jointly
smooth convex rounding through regular embedded arcs. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Function Metric Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- One choice of corner radius gives a regular embedded smoothing for
every member of a compact family, without restricting the turning
angles. Each fixed external affine germ is kept exactly. -/
theorem exists_smooth_regular_rounding_with_initial_velocity_and_locality_and_linear_levels
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℝ → ℂ) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (p : unitInterval → ℝ → ℂ)
    (hp : ∀ s : unitInterval, InjOn (p s) (Icc (t 0) (t (n + 1))))
    (hpCont : Continuous (fun q : unitInterval × Icc (t 0) (t (n + 1)) => p q.1 q.2))
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i)
    (target : ℝ → ℂ) :
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    (∀ i ≤ n, ∀ s : unitInterval, EqOn (p s) (A i s.val) (Icc (t i) (t (i + 1)))) →
    (∀ r > (0 : ℝ), 8*r < d → ∀ i ≤ n, ∀ x ∈ Icc (t 0) (t (n+1)),
      x ∈ Icc (t i-r) (t (i+1)+r) → ‖v i 0-target x‖ ≤ η₀) →
    ∃ r > (0 : ℝ), ∃ F : ℝ × ℝ → ℂ,
      8 * r < d ∧ ContDiff ℝ ∞ F ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)), ‖F (s.val, x) - p s x‖ ≤ η) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc (t 0) (t (n + 1)))) ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)),
        deriv (fun z => F (s.val, z)) x ≠ 0) ∧
      (∀ x ∈ Icc (t 0) (t (n+1)), ‖deriv (fun z => F (0,z)) x-target x‖ ≤ η₀) ∧
      (∀ s x, x ≤ t 1 - r → F (s, x) = A 0 s x) ∧
      (∀ s x, t n + r ≤ x → F (s, x) = A n s x) ∧
      (∀ i < n, ∀ s x, x ∈ Icc (t i + r) (t (i + 1) - r) → F (s, x) = A i s x) ∧
      (∀ (s x : ℝ), x ∈ Icc (t 0) (t (n+1)) →
        (∀ i ≤ n, x ∈ Icc (t i-r) (t (i+1)+r) → w i s=w i 0 ∧ w (i+1) s=w (i+1) 0) →
        F (s,x)=F (0,x)) ∧
      ∀ (s : ℝ) (L : ℂ →ₗ[ℝ] ℝ) (r : ℝ), (∀ i ≤ n+1, L (w i s) = r) →
        ∀ x ∈ Icc (t 0) (t (n+1)), L (F (s,x)) = r := by
  let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
  let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
  dsimp only
  intro hP hIdeal
  let J := Icc (t 0) (t (n + 1))
  let I := unitInterval
  let P (q : I × J) := p q.1 q.2
  have hPInj (s : I) : Injective (fun x : J => P (s, x)) := by
    intro x y he
    exact Subtype.ext (hp s x.prop y.prop he)
  obtain ⟨δ, hδ, hFar⟩ := exists_uniform_far_injectivity_of_approximation P hpCont hPInj
    (show 0 < d / 4 by positivity)
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) :=
    (show ContDiff ℝ ∞ (fun _ : ℝ => (t (i + 1) - t i)⁻¹) from contDiff_const).smul
      ((hw (i + 1)).sub (hw i))
  have hVBound (m : ℕ) : ∃ B ≥ (1 : ℝ),
      ∀ i < m, ∀ s : I, ‖v (i + 1) s.val - v i s.val‖ ≤ B := by
    induction m with
    | zero => exact ⟨1, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      obtain ⟨B, hB, hOld⟩ := ih
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        (((hv (m + 1)).sub (hv m)).continuous.continuousOn)
      refine ⟨max B C, hB.trans (le_max_left _ _), fun i hi s => ?_⟩
      by_cases he : i = m
      · subst i
        exact (hC _ s.prop).trans (le_max_right _ _)
      exact (hOld i (by omega) s).trans (le_max_left _ _)
  obtain ⟨B, hB, hVel⟩ := hVBound n
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let τ := min η δ
  let r := min (d / 16) (τ / (3 * B))
  have hr : 0 < r := lt_min (by positivity) (div_pos (lt_min hη hδ) (by positivity))
  have hr₀ : r ≤ d / 16 := min_le_left _ _
  have hrSmall : 8 * r < d := by linarith
  have hGap' (i : ℕ) (hi : i < n) : 2 * r < t (i + 1) - t i := by linarith [hGap i hi.le]
  have hrB₀ : r ≤ τ / (3 * B) := min_le_right _ _
  have hrB : 3 * r * B ≤ τ := by
    linarith [(le_div_iff₀ (show 0 < 3 * B by positivity)).mp hrB₀]
  obtain ⟨round, F, hF, hRound, hRoundL, _, hSlope, hLeft, hRight, hMiddle, hCorner⟩ :=
    exists_joint_smooth_convex_rounding_of_moving_secants t ht w hw n r hr hGap'
  have hClose (s : I) (x : ℝ) (hx : x ∈ J) : ‖F (s.val, x) - p s x‖ ≤ τ := by
    exact (norm_sub_le_of_polygon_convex_rounding t ht n hn (fun i => w i s.val)
      round hRound hSlope (p s) (fun z => F (s.val, z)) hr hrSmall hB'.le hGap
      (hRoundL _ le_rfl) (fun i hi => hVel i hi s) (fun i hi => hP i hi s)
      (hLeft s.val) (hRight s.val) (fun i hi z hz => hMiddle i hi s.val z hz)
      (fun i hi z hz => hCorner i hi s.val z hz) x hx).trans hrB
  let Q (q : I × J) := F (q.1.val, q.2.val)
  have hBound : ∀ q : I × J, dist (Q q) (P q) ≤ δ := by
    intro q
    exact (dist_eq_norm (Q q) (P q)).trans_le
      ((hClose q.1 q.2 q.2.prop).trans (min_le_right _ _))
  have hNear (s : I) (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) (hδ' : y - x < d / 4) :
      ∃ L : ℂ →L[ℝ] ℝ, ∀ z ∈ Icc x y, 0 < L (deriv (fun u => F (s.val, u)) z) := by
    exact exists_positive_projection_between_nearby_rounded_secant_parameters t ht n hn (fun i => w i s.val)
      round hRound hSlope (p s) (fun z => F (s.val, z))
      (hF.comp (contDiff_const.prodMk contDiff_id)) (hp s) hr hrSmall hGap
      (fun i hi => hP i hi s) (hLeft s.val) (hRight s.val)
      (fun i hi z hz => hMiddle i hi s.val z hz) (fun i hi z hz => hCorner i hi s.val z hz)
      x hx y hy hxy hδ'
  have hOrder (s : I) (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
      F (s.val, x) ≠ F (s.val, y) := by
    by_cases hD : d / 4 ≤ y - x
    · let xx : J := ⟨x, hx⟩
      let yy : J := ⟨y, hy⟩
      have hD' : d / 4 ≤ dist xx yy := by
        change d / 4 ≤ dist x y
        rw [dist_comm x y, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
        exact hD
      exact hFar Q hBound s xx yy hD'
    obtain ⟨L, hL⟩ := hNear s x y hx hy hxy.le (lt_of_not_ge hD)
    let R (u : ℝ) := F (s.val, u)
    have hr' : ContDiff ℝ ∞ R := hF.comp (contDiff_const.prodMk contDiff_id)
    have hMono : StrictMonoOn (L ∘ R) (Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (L.continuous.comp hr'.continuous).continuousOn
      intro z hz
      have hz' := (L.hasFDerivAt.comp_hasDerivAt z (hr'.differentiable (by simp) z).hasDerivAt).deriv
      rw [hz']
      exact hL z (interior_subset hz)
    intro he
    exact (hMono ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy).ne (congrArg L he)
  have hNearInitial :
      ∀ x ∈ J, ‖deriv (fun z => F (0,z)) x-target x‖ ≤ η₀ := by
    exact norm_rounded_polygon_velocity_sub_le_of_nearby_secants
      t ht n hn (fun i => w i 0) round hRound hSlope (fun z => F (0,z))
        (hF.comp (contDiff_const.prodMk contDiff_id))
        hr hrSmall hGap target (hLeft 0) (hRight 0) (fun i hi x hx => hMiddle i hi 0 x hx)
        (fun i hi x hx => hCorner i hi 0 x hx) (hIdeal r hr hrSmall)
  refine ⟨r, hr, F, hrSmall, hF, fun s x hx => (hClose s x hx).trans (min_le_left _ _), ?_, ?_,
    hNearInitial, hLeft, hRight, hMiddle, ?_, ?_⟩
  · intro s x hx y hy he
    rcases lt_trichotomy x y with hl | hh | hg
    · exact (hOrder s x y hx hy hl he).elim
    · exact hh
    · exact (hOrder s y x hy hx hg he.symm).elim
  · intro s x hx he
    obtain ⟨L, hL⟩ := hNear s x x hx hx le_rfl (by rw [sub_self]; positivity)
    have h := hL x ⟨le_rfl, le_rfl⟩
    rw [he, map_zero] at h
    exact (lt_irrefl _ h).elim
  · exact rounded_polygon_phase_eq_of_fixed_incident_vertices t ht n hn w F round
      hr hrSmall hGap hLeft hRight hMiddle hCorner

  · intro s L level hLevel
    exact rounded_polygon_eq_linear_level_of_vertices t ht n hn (fun i => w i s) (fun x => F (s,x)) round L level
      hr hrSmall hGap hLevel (hLeft s) (hRight s) (fun i hi x hx => hMiddle i hi s x hx)
      (fun i hi x hx => hCorner i hi s x hx)

/-- Keep the original initial velocity and locality of each rounded arc. -/
theorem exists_smooth_regular_rounding_with_initial_velocity_and_locality
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℝ → ℂ) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (p : unitInterval → ℝ → ℂ)
    (hp : ∀ s : unitInterval, InjOn (p s) (Icc (t 0) (t (n + 1))))
    (hpCont : Continuous (fun q : unitInterval × Icc (t 0) (t (n + 1)) => p q.1 q.2))
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i)
    (target : ℝ → ℂ) :
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    (∀ i ≤ n, ∀ s : unitInterval, EqOn (p s) (A i s.val) (Icc (t i) (t (i + 1)))) →
    (∀ r > (0 : ℝ), 8*r < d → ∀ i ≤ n, ∀ x ∈ Icc (t 0) (t (n+1)),
      x ∈ Icc (t i-r) (t (i+1)+r) → ‖v i 0-target x‖ ≤ η₀) →
    ∃ r > (0 : ℝ), ∃ F : ℝ × ℝ → ℂ,
      8 * r < d ∧ ContDiff ℝ ∞ F ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)), ‖F (s.val, x) - p s x‖ ≤ η) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc (t 0) (t (n + 1)))) ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)),
        deriv (fun z => F (s.val, z)) x ≠ 0) ∧
      (∀ x ∈ Icc (t 0) (t (n+1)), ‖deriv (fun z => F (0,z)) x-target x‖ ≤ η₀) ∧
      (∀ s x, x ≤ t 1 - r → F (s, x) = A 0 s x) ∧
      (∀ s x, t n + r ≤ x → F (s, x) = A n s x) ∧
      (∀ i < n, ∀ s x, x ∈ Icc (t i + r) (t (i + 1) - r) → F (s, x) = A i s x) ∧
      ∀ (s x : ℝ), x ∈ Icc (t 0) (t (n+1)) →
        (∀ i ≤ n, x ∈ Icc (t i-r) (t (i+1)+r) → w i s=w i 0 ∧ w (i+1) s=w (i+1) 0) →
        F (s,x)=F (0,x) := by
  dsimp only
  intro hP hVel
  obtain ⟨r,hr,F,hrD,hF,hNear,hSimple,hReg,hVC,hLeft,hRight,hMiddle,hLocal,_⟩ :=
    exists_smooth_regular_rounding_with_initial_velocity_and_locality_and_linear_levels t ht n hn w hw p hp hpCont hd hη hGap target hP hVel
  exact ⟨r,hr,F,hrD,hF,hNear,hSimple,hReg,hVC,hLeft,hRight,hMiddle,hLocal⟩


end WP.Spectral.RelativeGeodesic

end SmoothEmbeddedPolygonFamilyWithLocality

noncomputable section SmoothVertexTrackWithInnerSupport

/-! A finite safe literal vertex schedule has one smooth rounding
with original initial velocities and fixed exterior affine tails. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000

open Function Metric Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- Round a finite safe affine vertex track with exact tail germs.
The first rounded arc preserves the original C1 control, and the last
one remains inside its specified open terminal region. -/
theorem exists_smooth_vertex_track_with_initial_velocity_and_inner_support_and_terminal_level
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (W : ℕ → ℕ → ℂ) (m : ℕ) (hm : 0 < m)
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (hTail : ∀ j ∈ ({0,1,n,n+1} : Set ℕ), ∀ i ≤ m, W i j=W 0 j)
    (U moving Uend : Set ℂ) (hU : IsOpen U) (hW : IsOpen moving) (hUend : IsOpen Uend)
    {a b : ℝ} (hAB : Icc a b ⊆ Icc (t 0) (t (n+1)))
    (first last : ℝ → ℂ) (hlast : Continuous last)
    (hEnd : MapsTo last (Icc (t 0) (t (n+1))) Uend)
    (target : ℝ → ℂ) :
    let J := Icc (t 0) (t (n+1))
    let cell (w : ℕ → ℂ) (j : ℕ) (x : ℝ) :=
      w j+(x-t j) • ((t (j+1)-t j)⁻¹ • (w (j+1)-w j))
    (∀ j ≤ n, EqOn first (cell (W 0) j) (Icc (t j) (t (j+1)))) →
    (∀ j ≤ n, EqOn last (cell (W m) j) (Icc (t j) (t (j+1)))) →
    (∀ i < m, ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ p : ℝ → ℂ, InjOn p J ∧ MapsTo p J U ∧ MapsTo p (Icc a b) moving ∧
        ∀ j ≤ n, EqOn p (cell (fun k => W i k+s • (W (i+1) k-W i k)) j)
          (Icc (t j) (t (j+1)))) →
    (∀ r > (0 : ℝ), 8*r<d → ∀ i ≤ n, ∀ x ∈ J, x ∈ Icc (t i-r) (t (i+1)+r) →
      ‖(t (i+1)-t i)⁻¹ • (W 0 (i+1)-W 0 i)-target x‖ ≤ η₀) →
    ∃ r > (0 : ℝ), ∃ F : ℝ×ℝ → ℂ, 8*r<d ∧ ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-first x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-target x‖ ≤ η₀) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧ MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      (∀ s : unitInterval, MapsTo (fun x => F (s.val,x)) (Icc a b) moving) ∧
      MapsTo (fun x => F (1,x)) J Uend ∧
      F (0,t 0)=first (t 0) ∧ F (0,t (n+1))=first (t (n+1)) ∧
      (∀ s x, x ≤ t 1-r → F (s,x)=F (0,x)) ∧
      (∀ s x, t n+r ≤ x → F (s,x)=F (0,x)) ∧
      (∀ s x, x ∈ J →
        (∀ j ≤ n, x ∈ Icc (t j-r) (t (j+1)+r) →
          (∀ i ≤ m, W i j=W 0 j) ∧ (∀ i ≤ m, W i (j+1)=W 0 (j+1))) →
        F (s,x)=F (0,x)) ∧
      ∀ (L : ℂ →ₗ[ℝ] ℝ) (r : ℝ), (∀ j ≤ n+1, L (W m j) = r) →
        ∀ x ∈ J, L (F (1,x)) = r := by
  let J := Icc (t 0) (t (n+1))
  let cell (w : ℕ → ℂ) (j : ℕ) (x : ℝ) :=
    w j+(x-t j) • ((t (j+1)-t j)⁻¹ • (w (j+1)-w j))
  dsimp only
  intro hFirst hLast hStage hVel
  obtain ⟨v,hv,hZero,hFinal,hStep,hConstant⟩ := exists_smooth_finite_vertex_schedule W m
  let w (i : ℕ) (s : ℝ) := v i ((m : ℝ)*s)
  have hw (i : ℕ) : ContDiff ℝ ∞ (w i) := (hv i).comp (contDiff_const.mul contDiff_id)
  obtain ⟨P,hP,_,_,hPoly⟩ := exists_continuous_parametric_polyline t ht w (fun i => (hw i).continuous) n
  let Q (s : unitInterval) (x : ℝ) := P (s.val,x)
  have hQCont : Continuous (fun q : unitInterval × J => Q q.1 q.2) :=
    hP.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hQSafe (s : unitInterval) : InjOn (Q s) J ∧ MapsTo (Q s) J U ∧ MapsTo (Q s) (Icc a b) moving := by
    let r := (m : ℝ)*s.val
    have hr : r ∈ Icc (0 : ℝ) m :=
      ⟨mul_nonneg (Nat.cast_nonneg _) s.prop.1,
        mul_le_of_le_one_right (Nat.cast_nonneg _) s.prop.2⟩
    have hr' : r ∈ Icc (↑(0 : ℕ) : ℝ) m := by simpa only [Nat.cast_zero] using hr
    obtain ⟨i,hi,hs⟩ := exists_cell_of_finite_parameter_partition (fun i : ℕ => (i : ℝ)) m hm r hr'
    have hs' : r ∈ Icc (i : ℝ) ((i : ℝ)+1) := by simpa only [Nat.cast_succ] using hs
    let τ := Real.smoothTransition (r-i)
    obtain ⟨p,hp,hpIn,hpW,hpCell⟩ := hStage i hi τ
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    have hVertex (j : ℕ) : w j s.val = W i j+τ • (W (i+1) j-W i j) := hStep i hi j r hs'
    have hEq : EqOn (Q s) p J := by
      intro x hx
      obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
      change P (s.val,x)=p x
      have hN : j≤n := by omega
      rw [hPoly j hN s.val x hx',hpCell j hN hx']
      dsimp only
      rw [hVertex j,hVertex (j+1)]
    exact ⟨hp.congr hEq.symm,hpIn.congr hEq.symm,hpW.congr (fun x hx => (hEq (hAB hx)).symm)⟩
  have hw₀ (j : ℕ) : w j 0=W 0 j := hZero j _ (by simp)
  have hw₁ (j : ℕ) : w j 1=W m j := hFinal j _ (by simp)
  have hInitial (x : ℝ) (hx : x ∈ J) : Q 0 x=first x := by
    obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    change P (0,x)=first x
    rw [hPoly j (by omega) 0 x hx',hFirst j (by omega) hx']
    dsimp only
    rw [hw₀ j,hw₀ (j+1)]
  have hTerminal (x : ℝ) (hx : x ∈ J) : Q 1 x=last x := by
    obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    change P (1,x)=last x
    rw [hPoly j (by omega) 1 x hx',hLast j (by omega) hx']
    dsimp only
    rw [hw₁ j,hw₁ (j+1)]
  let S := range (fun p : unitInterval × J => Q p.1 p.2)
  have hCompact : IsCompact S := isCompact_range hQCont
  have hSU : S ⊆ U := by
    rintro _ ⟨⟨s,x⟩,rfl⟩
    exact (hQSafe s).2.1 x.prop
  obtain ⟨ε,hε,hThick⟩ := hCompact.exists_thickening_subset_open hU hSU
  obtain ⟨ε',hε',hThick'⟩ := (isCompact_Icc.image hlast).exists_thickening_subset_open
    hUend (mapsTo_iff_image_subset.mp hEnd)
  let S' := range (fun p : unitInterval × Icc a b => Q p.1 p.2)
  have hCompactW : IsCompact S' := isCompact_range (hP.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  have hSW : S' ⊆ moving := by
    rintro _ ⟨⟨s,x⟩,rfl⟩
    exact (hQSafe s).2.2 x.prop
  obtain ⟨εW,hεW,hWThick⟩ := hCompactW.exists_thickening_subset_open hW hSW
  let tol := min η (min (ε/2) (min (ε'/2) (εW/2)))
  have hTol : 0<tol := lt_min hη (lt_min (half_pos hε) (lt_min (half_pos hε') (half_pos hεW)))
  have hTol₁ : tol<ε := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hRest : tol ≤ min (ε'/2) (εW/2) := (min_le_right _ _).trans (min_le_right _ _)
  have hTol₂ : tol<ε' := (hRest.trans (min_le_left _ _)).trans_lt (half_lt_self hε')
  have hTolW : tol<εW := (hRest.trans (min_le_right _ _)).trans_lt (half_lt_self hεW)
  obtain ⟨r,hr,F,hRange,hF,hClose,hSimple,hReg,hVC,hLeft,hRight,_,hLocal,hLevel⟩ :=
    exists_smooth_regular_rounding_with_initial_velocity_and_locality_and_linear_levels
      t ht n hn w hw Q (fun s => (hQSafe s).1) hQCont hd hTol hGap target
      (fun j hj s _ hx => hPoly j hj s.val _ hx)
      (fun r hr hR j hj x hx hx' => by
        change ‖(t (j+1)-t j)⁻¹ • (w (j+1) 0-w j 0)-target x‖ ≤ η₀
        rw [hw₀ j,hw₀ (j+1)]
        exact hVel r hr hR j hj x hx hx')
  have hA : t 0 ≤ t 1-r := by linarith [hGap 0 (Nat.zero_le _)]
  have hB : t n+r ≤ t (n+1) := by linarith [hGap n le_rfl]
  have hF0 : F (0,t 0)=first (t 0) := by
    rw [hLeft 0 _ hA,←hInitial _ ⟨le_rfl,(ht (by omega : 0 < n+1)).le⟩]
    change _=P (0,t 0)
    exact (hPoly 0 (Nat.zero_le _) 0 _ ⟨le_rfl,(ht Nat.zero_lt_one).le⟩).symm
  have hF1 : F (0,t (n+1))=first (t (n+1)) := by
    rw [hRight 0 _ hB,←hInitial _ ⟨(ht (by omega : 0 < n+1)).le,le_rfl⟩]
    change _=P (0,t (n+1))
    exact (hPoly n le_rfl 0 _ ⟨(ht (Nat.lt_succ_self _)).le,le_rfl⟩).symm
  refine ⟨r,hr,F,hRange,hF,?_,?_,?_,?_,hF0,hF1,?_,?_,?_,?_⟩
  · intro x hx
    have h := hClose 0 x hx
    rw [hInitial x hx] at h
    exact ⟨h.trans (min_le_left _ _),hVC x hx⟩
  · intro s
    refine ⟨hSimple s,?_,hReg s⟩
    intro x hx
    have hTrack : Q s x ∈ S := ⟨(s,⟨x,hx⟩),rfl⟩
    apply hThick (ball_subset_thickening hTrack ε ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hClose s x hx).trans_lt hTol₁
  · intro s x hx
    have hTrack : Q s x ∈ S' := ⟨(s,⟨x,hx⟩),rfl⟩
    apply hWThick (ball_subset_thickening hTrack εW ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hClose s x (hAB hx)).trans_lt hTolW
  · intro x hx
    apply hThick' (ball_subset_thickening (mem_image_of_mem last hx) ε' ?_)
    rw [mem_ball,dist_eq_norm,←hTerminal x hx]
    exact (hClose 1 x hx).trans_lt hTol₂
  · intro s x hx
    rw [hLeft s x hx,hLeft 0 x hx]
    have h₀ := hConstant 0 (hTail 0 (by simp))
    have h₁ := hConstant 1 (hTail 1 (by simp))
    change w 0 s+(x-t 0) • ((t 1-t 0)⁻¹ • (w 1 s-w 0 s)) = _
    dsimp only [w]
    rw [h₀,h₁,h₀,h₁]
  · intro s x hx
    rw [hRight s x hx,hRight 0 x hx]
    have h₀ := hConstant n (hTail n (by simp))
    have h₁ := hConstant (n+1) (hTail (n+1) (by simp))
    dsimp only [w]
    rw [h₀,h₁,h₀,h₁]

  · intro s x hx hStable
    apply hLocal s x hx
    intro j hj hTime
    obtain ⟨hJ,hJ'⟩ := hStable j hj hTime
    exact ⟨(hConstant j hJ ((m : ℝ)*s)).trans (hw₀ j).symm,
      (hConstant (j+1) hJ' ((m : ℝ)*s)).trans (hw₀ (j+1)).symm⟩

  · intro L r hTerminal
    exact hLevel 1 L r (fun j hj => by rw [hw₁]; exact hTerminal j hj)

/-- Keep the original vertex track regular and all stationary cells fixed. -/
theorem exists_smooth_vertex_track_with_initial_velocity_and_inner_support
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (W : ℕ → ℕ → ℂ) (m : ℕ) (hm : 0 < m)
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (hTail : ∀ j ∈ ({0,1,n,n+1} : Set ℕ), ∀ i ≤ m, W i j=W 0 j)
    (U moving Uend : Set ℂ) (hU : IsOpen U) (hW : IsOpen moving) (hUend : IsOpen Uend)
    {a b : ℝ} (hAB : Icc a b ⊆ Icc (t 0) (t (n+1)))
    (first last : ℝ → ℂ) (hlast : Continuous last)
    (hEnd : MapsTo last (Icc (t 0) (t (n+1))) Uend)
    (target : ℝ → ℂ) :
    let J := Icc (t 0) (t (n+1))
    let cell (w : ℕ → ℂ) (j : ℕ) (x : ℝ) :=
      w j+(x-t j) • ((t (j+1)-t j)⁻¹ • (w (j+1)-w j))
    (∀ j ≤ n, EqOn first (cell (W 0) j) (Icc (t j) (t (j+1)))) →
    (∀ j ≤ n, EqOn last (cell (W m) j) (Icc (t j) (t (j+1)))) →
    (∀ i < m, ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ p : ℝ → ℂ, InjOn p J ∧ MapsTo p J U ∧ MapsTo p (Icc a b) moving ∧
        ∀ j ≤ n, EqOn p (cell (fun k => W i k+s • (W (i+1) k-W i k)) j)
          (Icc (t j) (t (j+1)))) →
    (∀ r > (0 : ℝ), 8*r<d → ∀ i ≤ n, ∀ x ∈ J, x ∈ Icc (t i-r) (t (i+1)+r) →
      ‖(t (i+1)-t i)⁻¹ • (W 0 (i+1)-W 0 i)-target x‖ ≤ η₀) →
    ∃ r > (0 : ℝ), ∃ F : ℝ×ℝ → ℂ, 8*r<d ∧ ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-first x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-target x‖ ≤ η₀) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧ MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      (∀ s : unitInterval, MapsTo (fun x => F (s.val,x)) (Icc a b) moving) ∧
      MapsTo (fun x => F (1,x)) J Uend ∧
      F (0,t 0)=first (t 0) ∧ F (0,t (n+1))=first (t (n+1)) ∧
      (∀ s x, x ≤ t 1-r → F (s,x)=F (0,x)) ∧
      (∀ s x, t n+r ≤ x → F (s,x)=F (0,x)) ∧
      ∀ s x, x ∈ J →
        (∀ j ≤ n, x ∈ Icc (t j-r) (t (j+1)+r) →
          (∀ i ≤ m, W i j=W 0 j) ∧ (∀ i ≤ m, W i (j+1)=W 0 (j+1))) →
        F (s,x)=F (0,x) := by
  dsimp only
  intro hFirst hLast hStage hVel
  obtain ⟨r,hr,F,hrD,hF,hNear,hSafe,hNarrow,hEnd',hFirst',hLast',hLeft,hRight,hLocal,_⟩ :=
    exists_smooth_vertex_track_with_initial_velocity_and_inner_support_and_terminal_level t ht n hn W m hm hd hη hGap hTail U moving Uend hU hW hUend hAB
      first last hlast hEnd target hFirst hLast hStage hVel
  exact ⟨r,hr,F,hrD,hF,hNear,hSafe,hNarrow,hEnd',hFirst',hLast',hLeft,hRight,hLocal⟩


end WP.Spectral.RelativeGeodesic

end SmoothVertexTrackWithInnerSupport

noncomputable section TimedPolygonChordWithInnerSupport

/-! A finite ear schedule can keep its genuine active arc in a
narrower open sheet while its exterior still tracks the old curve. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- Run the existing complete timed ear schedule with a support equal
to the inner sheet together with the frozen exterior of the original
arc. Injectivity of every intermediate arc forces its active points
to remain inside the inner sheet. -/
theorem exists_timed_polygon_base_chord_with_inner_support
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (U W : Set ℂ) (hWU : W ⊆ U)
    (P : PolygonWithBase) (hGP : ClosedPolygon.AllTriplesNoncollinear P.polygon)
    (PArc : TimedPolygonArc t n P) :
    let J := Icc (t 0) (t (n+1))
    let a := t (PArc.slots 0)
    let b := t (PArc.slots (P.size+2))
    let I := Icc a b
    MapsTo PArc.arc J U → MapsTo PArc.arc I W →
    closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' W →
    ∃ q : ℝ → ℂ, ∃ Track : FiniteSafeVertexTrack t n U a b PArc.arc q,
      0 < Track.steps ∧ Continuous q ∧ InjOn q J ∧ MapsTo q J U ∧ MapsTo q I W ∧
      (∀ x ∈ I, q x = AffineMap.lineMap (PArc.arc a) (PArc.arc b) ((x-a)/(b-a))) ∧
      (∀ x, x ∉ Ioo a b → q x=PArc.arc x) ∧
      (∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j+1)),
        q x=AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j))) ∧
      ∀ i < Track.steps, ∀ s ∈ Icc (0 : ℝ) 1,
        ∃ g : ℝ → ℂ, InjOn g J ∧ MapsTo g J U ∧ MapsTo g I W ∧
          EqOn g PArc.arc (J \ I) ∧
          ∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j+1)), g x = AffineMap.lineMap
            (AffineMap.lineMap (Track.arcs i (t j)) (Track.arcs (i+1) (t j)) s)
            (AffineMap.lineMap (Track.arcs i (t (j+1))) (Track.arcs (i+1) (t (j+1))) s)
            ((x-t j)/(t (j+1)-t j)) := by
  let J := Icc (t 0) (t (n+1))
  let a := t (PArc.slots 0)
  let b := t (PArc.slots (P.size+2))
  let I := Icc a b
  let S := W ∪ (PArc.arc '' (J \ I))
  dsimp only
  intro hArc hNarrow hCap
  have hISub : I ⊆ J := Icc_subset_Icc
    (ht.monotone (Nat.zero_le _)) (ht.monotone PArc.lastSlot)
  have hArcS : MapsTo PArc.arc J S := by
    intro x hx
    by_cases h : x ∈ I
    · exact Or.inl (hNarrow h)
    exact Or.inr (mem_image_of_mem _ ⟨hx,h⟩)
  have hSU : S ⊆ U := by
    intro _ hx
    rcases hx with h | ⟨x,hx,rfl⟩
    · exact hWU h
    exact hArc hx.1
  obtain ⟨q,T,hPos,hChord,hOff⟩ := exists_timed_polygon_base_chord t ht n S P hGP PArc
    hArcS (hCap.trans (image_mono (show W ⊆ S from subset_union_left)))
  obtain ⟨hq,hqInj,hqS,hqCell⟩ := timed_polygon_base_chord_properties t ht n S P PArc q T
    hPos hChord hOff
  have hQu : MapsTo q J U := hqS.mono_right hSU
  have hNarrowOfFixed (g : ℝ → ℂ) (hInj : InjOn g J) (hImage : MapsTo g J S)
      (hFix : EqOn g PArc.arc (J \ I)) : MapsTo g I W := by
    intro x hx
    rcases hImage (hISub hx) with h | ⟨y,hy,hEq⟩
    · exact h
    have he : g x=g y := hEq.symm.trans (hFix hy).symm
    exact False.elim (hy.2 (hInj (hISub hx) hy.1 he ▸ hx))
  have hQW : MapsTo q I W := hNarrowOfFixed q hqInj hqS
    (fun x hx => hOff x (fun h => hx.2 (Ioo_subset_Icc_self h)))
  let Track : FiniteSafeVertexTrack t n U a b PArc.arc q :=
    ⟨T.steps,T.arcs,T.start,T.finish,T.fixed,by
      intro i hi s hs
      obtain ⟨g,hg,hS,hFine⟩ := T.safe i hi s hs
      exact ⟨g,hg,hS.mono_right hSU,hFine⟩⟩
  refine ⟨q,Track,hPos,hq,hqInj,hQu,hQW,hChord,hOff,hqCell,?_⟩
  intro i hi s hs
  obtain ⟨g,hg,hS,hFine⟩ := T.safe i hi s hs
  have hFixed : EqOn g PArc.arc (J \ I) := by
    intro x hx
    obtain ⟨j,hj,hCell⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx.1
    have hDisj : Disjoint (Icc (t j) (t (j+1))) (Ioo a b) := by
      by_cases h : j < PArc.slots 0
      · exact disjoint_left.mpr (fun y hy hz => hz.1.not_ge (hy.2.trans (ht.monotone (by omega))))
      by_cases h' : PArc.slots (P.size+2) ≤ j
      · exact disjoint_left.mpr (fun y hy hz => hz.2.not_ge ((ht.monotone h').trans hy.1))
      exact False.elim (hx.2 ⟨(ht.monotone (by omega : PArc.slots 0 ≤ j)).trans hCell.1,
        hCell.2.trans (ht.monotone (by omega : j+1 ≤ PArc.slots (P.size+2)))⟩)
    have htj : t j ≤ t (j+1) := (ht (Nat.lt_succ_self _)).le
    have hf₀ : t j ∉ Ioo a b :=
      fun h => disjoint_left.mp hDisj ⟨le_rfl,htj⟩ h
    have hf₁ : t (j+1) ∉ Ioo a b :=
      fun h => disjoint_left.mp hDisj ⟨htj,le_rfl⟩ h
    rw [hFine j (by omega) x hCell, T.fixed i hi.le hf₀, T.fixed i hi.le hf₁,
      T.fixed (i+1) (Nat.succ_le_of_lt hi) hf₀, T.fixed (i+1) (Nat.succ_le_of_lt hi) hf₁,
      AffineMap.lineMap_same_apply, AffineMap.lineMap_same_apply]
    exact (PArc.fineCell j (by omega) x hCell).symm
  exact ⟨g,hg,hS.mono_right hSU,hNarrowOfFixed g hg hS hFixed,hFixed,hFine⟩


end WP.Spectral.RelativeGeodesic

end TimedPolygonChordWithInnerSupport

noncomputable section TimedInputOfRegularRailReturnNested

/-! A regular original return and its two genuine transverse outer
margins supply a timed polygon in the same prescribed plane sheet. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

open Function Metric Set Schoenflies
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

private theorem regular_rail_lineMap (p q : ℂ) (x a b : ℝ) :
    AffineMap.lineMap p q ((x-a)/(b-a)) = p+(x-a) • ((b-a)⁻¹ • (q-p)) := by
  rw [AffineMap.lineMap_apply_module,smul_smul,div_eq_mul_inv]
  module

/-- At the original crossing times of a regular return, fine secants can
be made general position with the two exact original feet fixed. The
result is an embedded timed polygon in the same sheet, with the original
strict sides, arbitrarily small position error, and controlled initial
velocities for every sufficiently small common corner rounding. -/
theorem exists_timed_polygon_arc_of_regular_return_with_nested_margins
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) {a u v b η η₀ : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hη : 0 < η) (hη₀ : 0 < η₀)
    (hSimple : InjOn f (Icc a b)) (hReg : ∀ x ∈ Icc a b, deriv f x ≠ 0)
    (L : ℂ →L[ℝ] ℝ) (hL : Surjective L) (r : ℝ)
    (hUrail : L (f u)=r) (hVrail : L (f v)=r)
    (hAbove : ∀ x ∈ Ioo u v, r < L (f x))
    (hBelow : ∀ x ∈ Icc a b, x ∉ Icc u v → L (f x) < r)
    (U W : Set ℂ) (hU : IsOpen U) (hWopen : IsOpen W) (hIn : f '' Icc a b ⊆ U)
    {a' b' σ : ℝ} (hσ : 0<σ) (hAB : Icc a' b' ⊆ Icc a b) (hFeet : Icc u v ⊆ Icc a' b')
    (hNarrow : f '' Icc a' b' ⊆ W) (hRail : segment ℝ (f v) (f u) ⊆ W)
    (hExterior : IsPreconnected (complexToPolygonPlane '' W)ᶜ ∧
      ¬ Bornology.IsBounded (complexToPolygonPlane '' W)ᶜ) :
    ∃ (k : ℕ) (t : ℕ → ℝ) (d : ℝ) (P : PolygonWithBase)
      (B : TimedPolygonArc t (3*k-1) P), 2 < k ∧ StrictMono t ∧ 0 < d ∧
      t 0=a ∧ t k=u ∧ t (2*k)=v ∧ t (3*k)=b ∧
      P.size=k-2 ∧ B.slots=(fun j => k+j) ∧
      ClosedPolygon.AllTriplesNoncollinear P.polygon ∧
      MapsTo B.arc (Icc a b) U ∧ MapsTo B.arc (Icc a' b') W ∧
      closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' W ∧
      (∀ x ∈ Icc a b, ‖B.arc x-f x‖ ≤ η) ∧ B.arc a=f a ∧ B.arc b=f b ∧
      B.arc u=f u ∧ B.arc v=f v ∧
      (∀ x ∈ Icc a b, x ∉ Icc u v → L (B.arc x) < r) ∧
      (∀ i < 3*k, d ≤ t (i+1)-t i ∧ t (i+1)-t i < σ) ∧
      ∀ ρ > (0 : ℝ), 8*ρ < d → ∀ i < 3*k, ∀ x ∈ Icc a b, x ∈ Icc (t i-ρ) (t (i+1)+ρ) →
        ‖(t (i+1)-t i)⁻¹ • (B.arc (t (i+1))-B.arc (t i))-deriv f x‖ ≤ η₀ := by
  let e := complexToPolygonPlane
  let J := Icc a b
  have hOldCompact : IsCompact (f '' J) := isCompact_Icc.image hf.continuous
  obtain ⟨ε,hε,hUthick⟩ := hOldCompact.exists_thickening_subset_open hU hIn
  have hNarrowCompact : IsCompact (f '' Icc a' b') := isCompact_Icc.image hf.continuous
  obtain ⟨ε',hε',hWthick⟩ := hNarrowCompact.exists_thickening_subset_open hWopen hNarrow
  let δ := min (ε/3) (min (ε'/3) (η/2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (half_pos hη))
  have hδ₁ : δ ≤ ε/3 := min_le_left _ _
  have hδW : δ ≤ ε'/3 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ η/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨μ,hμ,hVel⟩ := exists_mesh_of_nearby_perturbed_secant_velocities f hf (a := a) (b := b) hη₀
  let ν := min μ σ
  have hν : 0<ν := lt_min hμ hσ
  obtain ⟨k,hk,t,p,d,hd,ht,hA,hT₀,hT₁,hB,hGap,hp,_,_,hCell,hNear,hOldTrack⟩ :=
    exists_anchored_fine_secants_of_regular_arc f hf hau huv hvb hδ hν hSimple hReg
  let n := 3*k-1
  let m := k-2
  let A (j : ℕ) := k+j
  let w (j : ℕ) := f (t j)
  have hn : n+1=3*k := by dsimp [n]; omega
  have hm : k+m+2=2*k := by dsimp [m]; omega
  have hm' : k+(m+2)=2*k := by omega
  have hnB : t (n+1)=b := hn ▸ hB
  have hnPos : 0 < n := by omega
  have hPinj : InjOn p (Icc (t 0) (t (n+1))) := by
    rw [hA,hnB]
    simpa only [one_smul,add_sub_cancel] using hOldTrack 1 ⟨zero_le_one,le_rfl⟩
  have hDepth : ∀ i ≤ n, d ≤ t (i+1)-t i := fun i hi => (hGap i (by omega)).1
  let vertexAllowed (i : ℕ) := if k < i ∧ i < 2*k then {z : ℂ | r < L z} else univ
  have hWO (i : ℕ) : IsOpen (vertexAllowed i) := by
    dsimp only [vertexAllowed]
    split
    · exact isOpen_lt continuous_const L.continuous
    exact isOpen_univ
  have hW (i : ℕ) : w i ∈ vertexAllowed i := by
    dsimp only [vertexAllowed]
    split
    · rename_i hi
      apply hAbove
      rw [←hT₀,←hT₁]
      exact ⟨ht hi.1,ht hi.2⟩
    exact mem_univ _
  obtain ⟨z,q,hFixed,hZ,hGP,hq,hQCells,hNearP,hTrack⟩ :=
    exists_stable_general_position_perturbation_of_anchored_subpolygon
      t ht n hnPos k m (by omega) w p hp hPinj hd hδ (by positivity : 0 < d*η₀/4)
      hDepth (fun i hi => hCell i (by omega)) vertexAllowed hWO hW
  have hQZ (i : ℕ) (hi : i ≤ n+1) : q (t i)=z i := by
    by_cases hi' : i ≤ n
    · rw [hQCells i hi' _ ⟨le_rfl,(ht (Nat.lt_succ_self _)).le⟩,sub_self,zero_smul,add_zero]
    have he : i=n+1 := by omega
    subst i
    rw [hQCells n le_rfl _ ⟨(ht (Nat.lt_succ_self _)).le,le_rfl⟩,smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ht (Nat.lt_succ_self _)).ne'),one_smul,add_comm,sub_add_cancel]
  have hQFine (j : ℕ) (hj : j ≤ n) (x : ℝ) (hx : x ∈ Icc (t j) (t (j+1))) :
      q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
    rw [hQCells j hj x hx,hQZ j (by omega),hQZ (j+1) (by omega),regular_rail_lineMap]
  have hFoot₀ : q (t k)=f u := by
    rw [hQZ k (by omega),hFixed k (Or.inl le_rfl)]
    exact congrArg f hT₀
  have hFoot₁ : q (t (k+m+2))=f v := by
    rw [hQZ _ (by omega),hFixed _ (Or.inr le_rfl)]
    exact congrArg f (hm ▸ hT₁)
  have hSigns := timed_polyline_strict_sides_of_sample_rail_signs
    t ht n k m (by omega) q L r hQFine
    (hFoot₀.symm ▸ hUrail) (hFoot₁.symm ▸ hVrail)
    (fun j h₀ h₁ => by
      have hz := (hZ j (by omega)).1
      have h' : k < j ∧ j < 2*k := ⟨h₀,by omega⟩
      rw [show vertexAllowed j = {z : ℂ | r < L z} from ite_eq_left h'] at hz
      rw [hQZ j (by omega)]
      exact hz)
    (fun j hj h => by
      have hjx : t j ∈ J := by
        change t j ∈ Icc a b
        rw [←hA,←hnB]
        exact ⟨ht.monotone (Nat.zero_le _),ht.monotone hj⟩
      have hOut : t j ∉ Icc u v := by
        rw [←hT₀,←hT₁,←hm]
        rcases h with h | h
        · exact fun he => (ht h).not_ge he.1
        · exact fun he => (ht h).not_ge he.2
      rw [hQZ j hj,hFixed j (h.imp (·.le) (·.le))]
      exact hBelow _ hjx hOut)
  have hQClose (x : ℝ) (hx : x ∈ J) : ‖q x-f x‖ ≤ 2*δ := by
    have h' : x ∈ Icc (t 0) (t (n+1)) := by rwa [hA,hnB]
    calc
      _ ≤ ‖q x-p x‖ + ‖p x-f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2*δ := by linarith [hNearP x h',hNear x hx]
  have hQIn : MapsTo q J U := by
    intro x hx
    apply hUthick (ball_subset_thickening (mem_image_of_mem f hx) ε ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hQClose x hx).trans_lt (by linarith [hδ₁])
  have hQW : MapsTo q (Icc a' b') W := by
    intro x hx
    apply hWthick (ball_subset_thickening (mem_image_of_mem f hx) ε' ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hQClose x (hAB hx)).trans_lt (by linarith [hδW])
  have hQinj : InjOn q (Icc (t 0) (t (n+1))) := by
    simpa only [one_smul,add_sub_cancel] using hTrack 1 ⟨zero_le_one,le_rfl⟩
  have hAmono : StrictMono A := fun i j hij => Nat.add_lt_add_left hij k
  let L' : Plane →L[ℝ] ℝ := L.comp e.symm.toContinuousLinearMap
  have hL' : Surjective L' := hL.comp e.symm.surjective
  have hLin (z : ℂ) : L' (e z)=L z := by
    change L (e.symm (e z))=L z
    rw [e.symm_apply_apply]
  obtain ⟨P,B,hSize,hPGP,hSlots,hArc,hCarrier⟩ :=
    exists_timed_polygon_arc_of_supporting_rail m n t ht A hAmono (by change k+(m+2) ≤ n+1; omega)
      q hq hQinj hQFine
      (fun i hi x hx => by
        have hJ : A i ≤ n := by dsimp [A]; omega
        have hSucc : A i+1 = A (i+1) := by simp [A,Nat.add_assoc]
        have hx' : x ∈ Icc (t (A i)) (t (A i+1)) := by rwa [hSucc]
        rw [hQFine (A i) hJ x hx',hSucc,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,
          map_add,map_smul,map_smul])
      L' hL' r
      (by change L' (e (q (t k)))=r; rw [hLin,hFoot₀,hUrail])
      (by change L' (e (q (t (k+(m+2)))))=r; rw [hLin,←Nat.add_assoc,hFoot₁,hVrail])
      (fun x hx => by
        rw [hLin]
        apply hSigns.1
        change x ∈ Ioo (t k) (t (k+(m+2))) at hx
        simpa only [Nat.add_assoc] using hx)
      (fun x hx hOut => by
        rw [hLin]
        apply hSigns.2 x hx
        change x ∉ Icc (t k) (t (k+(m+2))) at hOut
        simpa only [Nat.add_assoc] using hOut)
      (fun i j l hi hj hl hij hjl hil => by
        rw [←map_sub,←map_sub,complexToPolygonPlane_det,hQZ _ (by dsimp [A]; omega),
          hQZ _ (by dsimp [A]; omega),hQZ _ (by dsimp [A]; omega)]
        exact hGP j i l hj hi hl hij.symm hil hjl)
  have hUcap : closure (inside P.polygon.carrier) ⊆ e '' W := by
    apply closed_polygon_region_subset_of_unbounded_exterior P.polygon _ _ hExterior.1 hExterior.2
    rw [hCarrier]
    apply union_subset
    · rintro _ ⟨x,hx,rfl⟩
      change x ∈ Icc (t k) (t (k+(m+2))) at hx
      rw [hm',hT₀,hT₁] at hx
      exact mem_image_of_mem e (hQW (hFeet hx))
    have hl : q (t (A (m+2)))=f v := by
      change q (t (k+(m+2)))=f v
      simpa only [Nat.add_assoc] using hFoot₁
    have hr : q (t (A 0))=f u := by simpa only [A,Nat.add_zero] using hFoot₀
    rw [hl,hr]
    have hImage : e '' segment ℝ (f v) (f u) = segment ℝ (e (f v)) (e (f u)) :=
      image_segment ℝ e.toLinearEquiv.toLinearMap.toAffineMap (f v) (f u)
    exact hImage ▸ image_mono hRail
  refine ⟨k,t,d,P,B,hk,ht,hd,hA,hT₀,hT₁,hB,hSize,hSlots,hPGP,by rw [hArc]; exact hQIn,by rw [hArc]; exact hQW,hUcap,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [hArc]
    exact (hQClose x hx).trans (by linarith [hδ₂])
  · rw [hArc,←hA,hQZ 0 (Nat.zero_le _),hFixed 0 (Or.inl (Nat.zero_le _))]
  · rw [hArc,←hnB,hQZ (n+1) le_rfl,hFixed (n+1) (Or.inr (by omega))]
  · rw [hArc,←hT₀,hFoot₀,hT₀]
  · rw [hArc,←hT₁,←hm,hFoot₁,hm,hT₁]
  · intro x hx hx'
    rw [hArc]
    apply hSigns.2 x (by rwa [hA,hnB])
    rwa [hT₀,hm,hT₁]
  · exact fun i hi => ⟨(hGap i hi).1,(hGap i hi).2.trans_le (min_le_right _ _)⟩
  · intro ρ hρ hSmall i hi x hx hx'
    rw [hArc,hQZ _ (by omega),hQZ _ (by omega)]
    exact hVel t n ht hA hnB d ρ hd hρ hSmall (fun j hj => ⟨(hGap j (by omega)).1,(hGap j (by omega)).2.trans_le (min_le_left _ _)⟩) z
      (fun j hj => (hZ j hj).2) i (by omega) x hx hx'


end WP.Spectral.RelativeGeodesic

end TimedInputOfRegularRailReturnNested

noncomputable section SmoothTimedPolygonRailEscapeTrackWithInnerSupport

/-! A regular smooth rail escape track with the C1 control of the
literal initial polygon and stationary outer tails. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000

open Function Metric Set Schoenflies
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

private theorem smooth_rail_escape_lineMap (p q : ℂ) (s : ℝ) :
    AffineMap.lineMap p q s = p+s • (q-p) := by
  rw [AffineMap.lineMap_apply_module]
  module

private theorem smooth_rail_escape_time_lineMap (p q : ℂ) (x a b : ℝ) :
    AffineMap.lineMap p q ((x-a)/(b-a)) = p+(x-a) • ((b-a)⁻¹ • (q-p)) := by
  rw [smooth_rail_escape_lineMap,smul_smul,div_eq_mul_inv]

/-- The actual timed ear geometry admits a joint smooth embedded
rounding of its strict escape. The initial derivative error is bounded
by the previously chosen literal vertex velocities. -/
theorem exists_smooth_timed_polygon_rail_escape_track_with_inner_support
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (P : PolygonWithBase) (hGP : ClosedPolygon.AllTriplesNoncollinear P.polygon)
    (PArc : TimedPolygonArc t n P)
    (hFirst : 1 < PArc.slots 0) (hLast : PArc.slots (P.size+2) < n)
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (U W : Set ℂ) (hU : IsOpen U) (hWopen : IsOpen W) (hWU : W ⊆ U)
    {a' b' σ : ℝ} (hAB : Icc a' b' ⊆ Icc (t 0) (t (n+1)))
    (hMesh : ∀ j≤n, t (j+1)-t j<σ)
    (L : ℂ →L[ℝ] ℝ) (u : ℂ) (hu : 0 < L u) (r : ℝ)
    (target : ℝ → ℂ) :
    let J := Icc (t 0) (t (n+1))
    let a := t (PArc.slots 0)
    let b := t (PArc.slots (P.size+2))
    Icc a b ⊆ Icc a' b' → MapsTo PArc.arc J U → MapsTo PArc.arc (Icc a' b') W →
    closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' W →
    L (PArc.arc a) = r → L (PArc.arc b) = r →
    (∀ x ∈ J, x ∉ Icc a b → L (PArc.arc x) < r) →
    (∀ ρ > (0 : ℝ), 8*ρ<d → ∀ i ≤ n, ∀ x ∈ J, x ∈ Icc (t i-ρ) (t (i+1)+ρ) →
      ‖(t (i+1)-t i)⁻¹ • (PArc.arc (t (i+1))-PArc.arc (t i))-target x‖ ≤ η₀) →
    ∃ ρ > (0 : ℝ), ∃ F : ℝ×ℝ → ℂ, 8*ρ<d ∧ ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-PArc.arc x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-target x‖ ≤ η₀) ∧
      (∀ x ∈ J, L (F (1,x)) < r) ∧
      F (0,t 0)=PArc.arc (t 0) ∧ F (0,t (n+1))=PArc.arc (t (n+1)) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧ MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      (∀ s : unitInterval, MapsTo (fun x => F (s.val,x)) (Icc a' b') W) ∧
      (∀ s x, x ≤ t 1-ρ → F (s,x)=F (0,x)) ∧
      (∀ s x, t n+ρ ≤ x → F (s,x)=F (0,x)) ∧
      ∀ s x, x∈J → (x≤a-2*σ ∨ b+2*σ≤x) → F (s,x)=F (0,x) := by
  let J := Icc (t 0) (t (n+1))
  let a := t (PArc.slots 0)
  let b := t (PArc.slots (P.size+2))
  dsimp only
  intro hNarrow hArc hArcW hPolygon hA hB hBelow hVel
  have hEnd (j : ℕ) (hj : j ≤ n+1) : t j ∈ J :=
    ⟨ht.monotone (Nat.zero_le _),ht.monotone hj⟩
  obtain ⟨q,T,hSteps,hq,hqInj,hqIn,hqActive,hChord,hOff,hqFine,hTrack⟩ :=
    exists_timed_polygon_base_chord_with_inner_support t ht n U W hWU P hGP PArc hArc
      (fun _ hx => hArcW (hNarrow hx)) hPolygon
  have hqNarrow : MapsTo q (Icc a' b') W := by
    intro x hx
    by_cases h : x ∈ Icc a b
    · exact hqActive h
    rw [hOff x (fun h' => h (Ioo_subset_Icc_self h'))]
    exact hArcW hx
  have hWeak (x : ℝ) (hx : x ∈ J) : L (q x) ≤ r := by
    by_cases h : x ∈ Icc a b
    · rw [hChord x h,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,hA,hB]
      simp only [smul_eq_mul]
      linarith
    rw [hOff x (fun h' => h (Ioo_subset_Icc_self h'))]
    exact (hBelow x hx h).le
  let tail : Set ℕ := {j | t j ∉ Icc a b}
  have hFourTail (j : ℕ) (hj : j ∈ ({0,1,n,n+1} : Set ℕ)) : j ≤ n+1 ∧ j ∈ tail := by
    change j=0 ∨ j=1 ∨ j=n ∨ j=n+1 at hj
    refine ⟨by rcases hj with h|h|h|h <;> omega,?_⟩
    change t j ∉ Icc a b
    rcases hj with h | h | h | h
    · exact fun h' => (ht (by change j < PArc.slots 0; omega)).not_ge h'.1
    · exact fun h' => (ht (by change j < PArc.slots 0; omega)).not_ge h'.1
    · exact fun h' => (ht (by change PArc.slots (P.size+2) < j; omega)).not_ge h'.2
    · exact fun h' => (ht (by change PArc.slots (P.size+2) < j; omega)).not_ge h'.2
  have hTailRail (j : ℕ) (hj : j ≤ n+1) (hTail : j ∈ tail) : L (q (t j)) < r := by
    have hOut : t j ∉ Icc a b := hTail
    rw [hOff _ (fun h' => hOut (Ioo_subset_Icc_self h'))]
    exact hBelow _ (hEnd j hj) hOut
  obtain ⟨ε,hε,hεW⟩ := (isCompact_Icc.image hq).exists_thickening_subset_open hWopen
    (mapsTo_iff_image_subset.mp hqNarrow)
  let tol := min η (ε/2)
  have hTol : 0<tol := lt_min hη (half_pos hε)
  have hTolW : tol<ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  obtain ⟨q',hq',hFixedTail,hq'Fine,hStrict,hEscape⟩ :=
    exists_stable_rail_escape_vertex_phase t ht n hn q hq hqInj hqFine U hU hqIn L u hu r
      hWeak tail hTailRail hd hTol hGap
  let V (i j : ℕ) := if i ≤ T.steps then T.arcs i (t j) else q' (t j)
  have hw (i : ℕ) (hi : i ≤ T.steps) (j : ℕ) : V i j = T.arcs i (t j) := ite_eq_left hi
  have hw' (j : ℕ) : V (T.steps+1) j = q' (t j) := ite_eq_right (by omega)
  have hTailV (j : ℕ) (hj : j ≤ n+1) (hTail : j ∈ tail) (i : ℕ) (hi : i ≤ T.steps+1) :
      V i j = V 0 j := by
    have hSame : t j ∉ Ioo a b := fun h => hTail (Ioo_subset_Icc_self h)
    rw [hw 0 (Nat.zero_le _) j,T.start]
    by_cases h : i ≤ T.steps
    · rw [hw i h j]
      exact T.fixed i h hSame
    have he : i = T.steps+1 := by omega
    rw [he,hw' j,hFixedTail j hj hTail]
    exact hOff _ hSame
  let S := {z : ℂ | L z < r}
  have hS : IsOpen S := isOpen_lt L.continuous continuous_const
  have hFinal : MapsTo q' J S := fun x hx => (hStrict x hx).1
  obtain ⟨ρ,hρ,F,hR,hF,hClose,hSimple,hNarrowSafe,hEnd,hF0,hF1,hLeft,hRight,hLocal⟩ :=
    exists_smooth_vertex_track_with_initial_velocity_and_inner_support
      t ht n hn V (T.steps+1) (by omega) hd hη hGap
      (fun j hj => hTailV j (hFourTail j hj).1 (hFourTail j hj).2) U W S hU hWopen hS hAB
      PArc.arc q' hq' hFinal target
      (fun j hj x hx => by
        dsimp only
        rw [hw 0 (Nat.zero_le _) j,hw 0 (Nat.zero_le _) (j+1),T.start,
          ←smooth_rail_escape_time_lineMap]
        exact PArc.fineCell j hj x hx)
      (fun j hj x hx => by
        dsimp only
        rw [hw' j,hw' (j+1),←smooth_rail_escape_time_lineMap]
        exact hq'Fine j hj x hx)
      (fun i hi s hs => by
        by_cases h : i < T.steps
        · obtain ⟨g,hg,hMap,hInside,hOutside,hCell⟩ := hTrack i h s hs
          refine ⟨g,hg,hMap,?_,?_⟩
          · intro x hx
            by_cases hx' : x ∈ Icc a b
            · exact hInside hx'
            have hEq : g x=PArc.arc x := hOutside ⟨hAB hx,hx'⟩
            exact hEq.symm ▸ hArcW hx
          intro j hj x hx
          rw [hCell j hj x hx,smooth_rail_escape_time_lineMap,smooth_rail_escape_lineMap,smooth_rail_escape_lineMap]
          simp only [hw i h.le,hw (i+1) (Nat.succ_le_of_lt h)]
        have he : i = T.steps := by omega
        subst i
        let g (x : ℝ) := AffineMap.lineMap (q x) (q' x) s
        obtain ⟨hg,hMap,hCell⟩ := hEscape s hs
        refine ⟨g,hg,hMap,?_,?_⟩
        · intro x hx
          apply hεW (ball_subset_thickening (mem_image_of_mem q hx) ε ?_)
          rw [mem_ball,dist_eq_norm]
          have hDiff : g x-q x=s • (q' x-q x) := by
            dsimp only [g]
            rw [AffineMap.lineMap_apply_module]
            module
          rw [hDiff,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
            (((hStrict x (hAB hx)).2).trans_lt hTolW)
        intro j hj x hx
        have heq := hCell j hj x hx
        change g x = AffineMap.lineMap (g (t j)) (g (t (j+1))) _ at heq
        dsimp only
        change g x = _
        rw [heq,hw _ le_rfl,hw _ le_rfl,hw',hw',T.finish,smooth_rail_escape_time_lineMap]
        unfold g
        rw [smooth_rail_escape_lineMap,smooth_rail_escape_lineMap])
      (fun ρ hρ hR j hj x hx hx' => by
        rw [hw 0 (Nat.zero_le _) j,hw 0 (Nat.zero_le _) (j+1),T.start]
        exact hVel ρ hρ hR j hj x hx hx')
  refine ⟨ρ,hρ,F,hR,hF,hClose,fun x hx => hEnd hx,hF0,hF1,hSimple,hNarrowSafe,hLeft,hRight,?_⟩
  intro s x hx hNear
  apply hLocal s x hx
  intro j hj hjx
  have hRσ : ρ<σ := by linarith [hGap 0 (Nat.zero_le n),hMesh 0 (Nat.zero_le n)]
  have hh := hMesh j hj
  have h₀ : t j ∈ Icc a b → False := by
    intro hT
    rcases hNear with h|h
    · linarith [hT.1,hjx.1]
    · linarith [hT.2,hjx.2]
  have h₁ : t (j+1) ∈ Icc a b → False := by
    intro hT
    rcases hNear with h|h
    · linarith [hT.1,hjx.1]
    · linarith [hT.2,hjx.2]
  exact ⟨hTailV j (by omega) h₀,hTailV (j+1) (by omega) h₁⟩


/-- Keep the exact level of the terminal rounded track while confining
every changing point to the original inner chart. -/
theorem exists_smooth_timed_polygon_terminal_level_track_with_inner_support
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (P : PolygonWithBase) (hGP : ClosedPolygon.AllTriplesNoncollinear P.polygon)
    (PArc : TimedPolygonArc t n P)
    (hFirst : 1 < PArc.slots 0) (hLast : PArc.slots (P.size+2) < n)
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (U W : Set ℂ) (hU : IsOpen U) (hWopen : IsOpen W) (hWU : W ⊆ U)
    {a' b' σ : ℝ} (hAB : Icc a' b' ⊆ Icc (t 0) (t (n+1)))
    (hMesh : ∀ j≤n, t (j+1)-t j<σ)
    (r : ℝ)
    (target : ℝ → ℂ) :
    let J := Icc (t 0) (t (n+1))
    let a := t (PArc.slots 0)
    let b := t (PArc.slots (P.size+2))
    Icc a b ⊆ Icc a' b' → MapsTo PArc.arc J U → MapsTo PArc.arc (Icc a' b') W →
    closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' W →
    (∀ x ∈ J, x ∉ Ioo a b → (PArc.arc x).im = r) →
    (∀ ρ > (0 : ℝ), 8*ρ<d → ∀ i ≤ n, ∀ x ∈ J, x ∈ Icc (t i-ρ) (t (i+1)+ρ) →
      ‖(t (i+1)-t i)⁻¹ • (PArc.arc (t (i+1))-PArc.arc (t i))-target x‖ ≤ η₀) →
    ∃ ρ > (0 : ℝ), ∃ F : ℝ×ℝ → ℂ, 8*ρ<d ∧ ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-PArc.arc x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-target x‖ ≤ η₀) ∧
      (∀ x ∈ J, (F (1,x)).im = r) ∧
      F (0,t 0)=PArc.arc (t 0) ∧ F (0,t (n+1))=PArc.arc (t (n+1)) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧ MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      (∀ s : unitInterval, MapsTo (fun x => F (s.val,x)) (Icc a' b') W) ∧
      (∀ s x, x ≤ t 1-ρ → F (s,x)=F (0,x)) ∧
      (∀ s x, t n+ρ ≤ x → F (s,x)=F (0,x)) ∧
      ∀ s x, x∈J → (x≤a-2*σ ∨ b+2*σ≤x) → F (s,x)=F (0,x) := by
  let J := Icc (t 0) (t (n+1))
  let a := t (PArc.slots 0)
  let b := t (PArc.slots (P.size+2))
  dsimp only
  intro hNarrow hArc hArcW hPolygon hFlat hVel
  have hEnd (j : ℕ) (hj : j ≤ n+1) : t j ∈ J :=
    ⟨ht.monotone (Nat.zero_le _),ht.monotone hj⟩
  obtain ⟨q,T,hSteps,hq,hqInj,hqIn,hqActive,hChord,hOff,hqFine,hTrack⟩ :=
    exists_timed_polygon_base_chord_with_inner_support t ht n U W hWU P hGP PArc hArc
      (fun _ hx => hArcW (hNarrow hx)) hPolygon
  have hqNarrow : MapsTo q (Icc a' b') W := by
    intro x hx
    by_cases h : x ∈ Icc a b
    · exact hqActive h
    rw [hOff x (fun h' => h (Ioo_subset_Icc_self h'))]
    exact hArcW hx
  let L := Complex.imCLM
  have ha : a ∈ J := hEnd _ ((PArc.strictSlots.monotone (show 0 ≤ P.size+2 by omega)).trans
    (hLast.le.trans (Nat.le_succ _)))
  have hb : b ∈ J := hEnd _ (hLast.le.trans (Nat.le_succ _))
  have haLevel : L (PArc.arc (t (PArc.slots 0))) = r := hFlat a ha (fun h => h.1.false)
  have hbLevel : L (PArc.arc (t (PArc.slots (P.size+2)))) = r := hFlat b hb (fun h => h.2.false)
  have hGoal (x : ℝ) (hx : x ∈ J) : L (q x) = r := by
    by_cases h : x ∈ Ioo a b
    · rw [hChord x (Ioo_subset_Icc_self h),AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,haLevel,hbLevel]
      simp only [smul_eq_mul]
      ring
    · rw [hOff x h]
      exact hFlat x hx h
  let V (i j : ℕ) := T.arcs i (t j)
  have hTailV (j : ℕ) (_ : j ≤ n+1) (hTail : t j ∉ Icc a b) (i : ℕ) (hi : i ≤ T.steps) :
      V i j = V 0 j := by
    change T.arcs i (t j) = T.arcs 0 (t j)
    rw [T.start]
    exact T.fixed i hi (fun h => hTail (Ioo_subset_Icc_self h))
  have hFour (j : ℕ) (hj : j ∈ ({0,1,n,n+1} : Set ℕ)) : j ≤ n+1 ∧ t j ∉ Icc a b := by
    change j=0 ∨ j=1 ∨ j=n ∨ j=n+1 at hj
    rcases hj with h | h | h | h
    · exact ⟨by omega,fun h' => (ht (by change j < PArc.slots 0; omega)).not_ge h'.1⟩
    · exact ⟨by omega,fun h' => (ht (by change j < PArc.slots 0; omega)).not_ge h'.1⟩
    · exact ⟨by omega,fun h' => (ht (by change PArc.slots (P.size+2) < j; omega)).not_ge h'.2⟩
    · exact ⟨by omega,fun h' => (ht (by change PArc.slots (P.size+2) < j; omega)).not_ge h'.2⟩
  obtain ⟨ρ,hρ,F,hR,hF,hClose,hSimple,hNarrowSafe,_,hF0,hF1,hLeft,hRight,hLocal,hLevel⟩ :=
    exists_smooth_vertex_track_with_initial_velocity_and_inner_support_and_terminal_level
      t ht n hn V T.steps hSteps hd hη hGap
      (fun j hj => hTailV j (hFour j hj).1 (hFour j hj).2) U W U hU hWopen hU hAB
      PArc.arc q hq hqIn target
      (fun j hj x hx => by
        change PArc.arc x = T.arcs 0 (t j)+(x-t j) •
          ((t (j+1)-t j)⁻¹ • (T.arcs 0 (t (j+1))-T.arcs 0 (t j)))
        rw [T.start,←smooth_rail_escape_time_lineMap]
        exact PArc.fineCell j hj x hx)
      (fun j hj x hx => by
        change q x = T.arcs T.steps (t j)+(x-t j) •
          ((t (j+1)-t j)⁻¹ • (T.arcs T.steps (t (j+1))-T.arcs T.steps (t j)))
        rw [T.finish,←smooth_rail_escape_time_lineMap]
        exact hqFine j hj x hx)
      (fun i hi s hs => by
        obtain ⟨g,hg,hMap,hInside,hOutside,hCell⟩ := hTrack i hi s hs
        refine ⟨g,hg,hMap,?_,?_⟩
        · intro x hx
          by_cases hx' : x ∈ Icc a b
          · exact hInside hx'
          have hEq : g x=PArc.arc x := hOutside ⟨hAB hx,hx'⟩
          exact hEq.symm ▸ hArcW hx
        · intro j hj x hx
          rw [hCell j hj x hx,smooth_rail_escape_time_lineMap,smooth_rail_escape_lineMap,smooth_rail_escape_lineMap])
      (fun ρ hρ hR j hj x hx hx' => by simpa only [V,T.start] using hVel ρ hρ hR j hj x hx hx')
  have hTerminal (j : ℕ) (hj : j ≤ n+1) : L (V T.steps j) = r := by
    change L (T.arcs T.steps (t j)) = r
    rw [T.finish]
    exact hGoal _ (hEnd j hj)
  refine ⟨ρ,hρ,F,hR,hF,hClose,hLevel L.toLinearMap r hTerminal,hF0,hF1,hSimple,hNarrowSafe,hLeft,hRight,?_⟩
  intro s x hx hNear
  apply hLocal s x hx
  intro j hj hjx
  have hRσ : ρ<σ := by linarith [hGap 0 (Nat.zero_le n),hMesh 0 (Nat.zero_le n)]
  have hh := hMesh j hj
  have h₀ : t j ∈ Icc a b → False := by
    intro hT
    rcases hNear with h|h
    · linarith [hT.1,hjx.1]
    · linarith [hT.2,hjx.2]
  have h₁ : t (j+1) ∈ Icc a b → False := by
    intro hT
    rcases hNear with h|h
    · linarith [hT.1,hjx.1]
    · linarith [hT.2,hjx.2]
  exact ⟨hTailV j (by omega) h₀,hTailV (j+1) (by omega) h₁⟩


end WP.Spectral.RelativeGeodesic

end SmoothTimedPolygonRailEscapeTrackWithInnerSupport

noncomputable section RegularArcC1Neighborhood

/-! Embedded regularity of a compact arc is uniform under C1 errors. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Function Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- The inverse Lipschitz bound of the old arc and the lower velocity
bound protect both embedding and regularity against C1 errors. -/
theorem exists_regular_arc_C1_neighborhood
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) {a b : ℝ} (hab : a<b)
    (hInj : InjOn f (Icc a b)) (hReg : ∀ x ∈ Icc a b, deriv f x≠0) :
    ∃ ε > (0 : ℝ), ∀ g : ℝ → ℂ, ContDiff ℝ 1 g →
      (∀ x ∈ Icc a b, ‖deriv g x-deriv f x‖ ≤ ε) →
      InjOn g (Icc a b) ∧ ∀ x ∈ Icc a b, deriv g x≠0 := by
  obtain ⟨c,hc,hLower⟩ := exists_positive_lower_lipschitz_bound_of_regular_arc f hab hf hInj hReg
  obtain ⟨x₀,hx₀,hMin⟩ := isCompact_Icc.exists_isMinOn (f := fun x => ‖deriv f x‖)
    ⟨a,le_rfl,hab.le⟩ hf.continuous_deriv_one.norm.continuousOn
  let m := ‖deriv f x₀‖
  have hm : 0 < m := norm_pos_iff.mpr (hReg x₀ hx₀)
  let ε := min (c/2) (m/2)
  have hε : 0<ε := lt_min (half_pos hc) (half_pos hm)
  have hεc : ε<c := (min_le_left _ _).trans_lt (half_lt_self hc)
  have hεm : ε < m := (min_le_right _ _).trans_lt (half_lt_self hm)
  refine ⟨ε,hε,?_⟩
  intro g hg hNear
  refine ⟨?_,?_⟩
  · have hOrdered (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
        (hst : s<t) : g s≠g t := by
      intro hEq
      let d (x : ℝ) := g x-f x
      have hd (x : ℝ) : HasDerivAt d (deriv g x-deriv f x) x :=
        ((hg.differentiable one_ne_zero x).hasDerivAt).sub ((hf.differentiable one_ne_zero x).hasDerivAt)
      have hBound (x : ℝ) (hx : x∈Ico s t) : ‖deriv g x-deriv f x‖ ≤ ε :=
        hNear x ⟨hs.1.trans hx.1,hx.2.le.trans ht.2⟩
      have hM := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun x _ => (hd x).hasDerivWithinAt) hBound t ⟨hst.le,le_rfl⟩
      have he : d t-d s = -(f t-f s) := by
        dsimp only [d]
        rw [hEq]
        abel
      rw [he,norm_neg] at hM
      have hC := hLower s hs t ht
      rw [abs_of_pos (sub_pos.mpr hst)] at hC
      exact ((mul_lt_mul_of_pos_right hεc (sub_pos.mpr hst)).not_ge (hC.trans hM))
    intro s hs t ht he
    rcases lt_trichotomy s t with h|h|h
    · exact (hOrdered s t hs ht h he).elim
    · exact h
    · exact (hOrdered t s ht hs h he.symm).elim
  · intro x hx hz
    have he := hNear x hx
    rw [hz,zero_sub,norm_neg] at he
    exact hεm.not_ge ((hMin hx).trans he)


end WP.Spectral.RelativeGeodesic

end RegularArcC1Neighborhood

noncomputable section RelativeRailEscapeGluingWithSeparatedSupport

/-! Restore the literal original exterior while retaining the whole
regular inner motion and a separate, wider tracking window. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000

open Filter Function Metric Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

/-- The moving phase stays in a cap separated from the stationary
restoration collars. A single a priori C1 bound then permits smooth
restoration of the literal original parametrization on the exterior. -/
theorem exists_relative_rail_gluing_with_separated_support_preserving_convex_values
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) {A a l c d r b B ζ : ℝ}
    (hA : A<a) (hal : a<l) (hlc : l<c) (hcd : c<d) (hdr : d<r) (hrb : r<b) (hB : b<B)
    (hζ : 0<ζ)
    (hSimple : InjOn f (Icc A B)) (hReg : ∀ x∈Icc A B, deriv f x≠0)
    (U W D : Set ℂ) (hU : IsOpen U) (hW : IsOpen W) (hDW : D ⊆ W)
    (hOldU : f '' Icc A B ⊆ U) (hOldW : f '' Icc a b ⊆ W)
    (hRemote : f '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ)
    (L : ℂ →L[ℝ] ℝ) (C : Set ℝ) (hC : Convex ℝ C) (hOldValue : ∀ x∈Icc A B, x ∉ Icc c d → L (f x) ∈ C) :
    let J := Icc A B
    let M := Icc a b
    let T := Icc c d
    ∃ η > (0 : ℝ), ∀ F : ℝ×ℝ → ℂ, ContDiff ℝ ∞ F →
      (∀ x∈J, ‖F (0,x)-f x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ η) →
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧
        MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x∈J, deriv (fun y => F (s.val,y)) x≠0) →
      (∀ s : unitInterval, MapsTo (fun x => F (s.val,x)) T D) →
      (∀ s x, x∉T → F (s,x)=F (0,x)) →
      (∀ x∈J, L (F (1,x)) ∈ C) →
      ∃ G : ℝ×ℝ → ℂ, ContDiff ℝ ∞ G ∧
        (∀ s x, x∉M → G (s,x)=f x) ∧
        (∀ x∈J, ‖G (0,x)-f x‖ ≤ ζ ∧ ‖deriv (fun y => G (0,y)) x-deriv f x‖ ≤ ζ) ∧
        (∀ s : unitInterval, InjOn (fun x => G (s.val,x)) J ∧
          MapsTo (fun x => G (s.val,x)) J U ∧
          ∀ x∈J, deriv (fun y => G (s.val,y)) x≠0) ∧
        (∀ s : unitInterval, MapsTo (fun x => G (s.val,x)) M W) ∧
        ∀ x∈J, L (G (1,x)) ∈ C := by
  let J := Icc A B
  let M := Icc a b
  let T := Icc c d
  let nearEnds := J \ Ioo l r
  let p (x : ℝ) := Real.smoothTransition ((x-a)/(l-a))
  let q (x : ℝ) := Real.smoothTransition ((b-x)/(b-r))
  let ψ (x : ℝ) := p x*q x
  have hψ : ContDiff ℝ ∞ ψ := by
    apply ContDiff.mul
    · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hψPos (x : ℝ) : 0≤ψ x := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hψLe (x : ℝ) : ψ x≤1 :=
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have hψ₁ (x : ℝ) (hx : x∈Icc l r) : ψ x=1 := by
    have hp : p x=1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hal)).mpr (by linarith [hx.1]))
    have hq : q x=1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hrb)).mpr (by linarith [hx.2]))
    simp only [ψ,hp,hq,mul_one]
  have hψ₀ (x : ℝ) (hx : x∉M) : ψ x=0 := by
    by_cases ha : x<a
    · have hp : p x=0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) (sub_pos.mpr hal).le)
      simp only [ψ,hp,zero_mul]
    have hb : b<x := lt_of_not_ge (fun he => hx ⟨le_of_not_gt ha,he⟩)
    have hq : q x=0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.le) (sub_pos.mpr hrb).le)
    simp only [ψ,hq,mul_zero]
  have hJ : IsCompact J := isCompact_Icc
  have hAB : A<B := by linarith
  have hMJ : M ⊆ J := Icc_subset_Icc hA.le hB.le
  have hCore (x : ℝ) (hx : x∈T) : x∈Ioo l r :=
    ⟨hlc.trans_le hx.1,hx.2.trans_lt hdr⟩
  obtain ⟨C,hC0⟩ := hJ.exists_bound_of_continuousOn
    (hψ.of_le (by simp : (1 : ℕ∞ω)≤∞)).continuous_deriv_one.continuousOn
  let K := max 0 C
  have hK : 0≤K := le_max_left _ _
  have hKD (x : ℝ) (hx : x∈J) : ‖deriv ψ x‖≤K := (hC0 x hx).trans (le_max_right _ _)
  obtain ⟨ε,hε,hSafe₀⟩ := exists_regular_arc_C1_neighborhood f (hf.of_le (by simp)) hAB hSimple hReg
  obtain ⟨δU,hδU,hThickU⟩ := (hJ.image hf.continuous).exists_thickening_subset_open hU hOldU
  obtain ⟨δW,hδW,hThickW⟩ := (isCompact_Icc.image hf.continuous).exists_thickening_subset_open hW hOldW
  have hEnds : IsCompact nearEnds := hJ.inter_right isOpen_Ioo.isClosed_compl
  obtain ⟨δR,hδR,hThickR⟩ := (hEnds.image hf.continuous).exists_thickening_subset_open
    isClosed_closure.isOpen_compl hRemote
  let δ := min δU (min δW δR)
  let μ := min ζ (min ε (δ/2))
  let η := μ/(K+2)
  have hδ : 0<δ := lt_min hδU (lt_min hδW hδR)
  have hμ : 0<μ := lt_min hζ (lt_min hε (half_pos hδ))
  have hη : 0<η := div_pos hμ (by linarith)
  have hηScale : (K+2)*η=μ := mul_div_cancel₀ _ (by linarith)
  have hημ : η≤μ := by nlinarith [hηScale]
  have hηδ : η<δ := ((hημ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hBounds (R : ℝ) (h : δ≤R) : η<R := hηδ.trans_le h
  refine ⟨η,hη,?_⟩
  intro F hF hNear hSafe hMoving hStationary hFinal
  let G (z : ℝ×ℝ) := f z.2+ψ z.2 • (F z-f z.2)
  let g (x : ℝ) := G (0,x)
  let f₀ (x : ℝ) := F (0,x)
  have hF₀ : ContDiff ℝ ∞ f₀ := hF.comp (contDiff_const.prodMk contDiff_id)
  have hG : ContDiff ℝ ∞ G := (hf.comp contDiff_snd).add
    ((hψ.comp contDiff_snd).smul (hF.sub (hf.comp contDiff_snd)))
  have hg : ContDiff ℝ ∞ g := hG.comp (contDiff_const.prodMk contDiff_id)
  have hgNear (x : ℝ) (hx : x∈J) : ‖g x-f x‖≤η ∧ ‖deriv g x-deriv f x‖≤(K+2)*η := by
    have hVal : g x-f x=ψ x • (f₀ x-f x) := by dsimp only [g,G,f₀]; abel
    have hNorm : ‖ψ x‖≤1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hψPos x)]; exact hψLe x
    have hD : HasDerivAt g
        (deriv f x+(ψ x • (deriv f₀ x-deriv f x)+deriv ψ x • (f₀ x-f x))) x :=
      ((hf.differentiable (by simp) x).hasDerivAt).add
        (((hψ.differentiable (by simp) x).hasDerivAt).smul
          (((hF₀.differentiable (by simp) x).hasDerivAt).sub ((hf.differentiable (by simp) x).hasDerivAt)))
    have hDiff : deriv g x-deriv f x =
        ψ x • (deriv f₀ x-deriv f x)+deriv ψ x • (f₀ x-f x) := by rw [hD.deriv]; abel
    constructor
    · rw [hVal,norm_smul]
      exact (mul_le_mul hNorm (hNear x hx).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [hDiff]
      calc
        _ ≤ ‖ψ x • (deriv f₀ x-deriv f x)‖+‖deriv ψ x • (f₀ x-f x)‖ := norm_add_le _ _
        _ ≤ 1*η+K*η := by
          rw [norm_smul,norm_smul]
          exact add_le_add (mul_le_mul hNorm (hNear x hx).2 (norm_nonneg _) zero_le_one)
            (mul_le_mul (hKD x hx) (hNear x hx).1 (norm_nonneg _) hK)
        _ ≤ (K+2)*η := by nlinarith
  have hgSafe := hSafe₀ g (hg.of_le (by simp))
    (fun x hx => (hgNear x hx).2.trans (hηScale ▸ (min_le_right _ _).trans (min_le_left _ _)))
  have hCoreEq (s x : ℝ) (hx : x∈Icc l r) : G (s,x)=F (s,x) := by
    dsimp only [G]
    rw [hψ₁ x hx,one_smul,add_comm,sub_add_cancel]
  have hStationaryEq (s x : ℝ) (hx : x∉T) : G (s,x)=g x := by
    dsimp only [G,g]
    rw [hStationary s x hx]
  have hGOutside (s x : ℝ) (hx : x∉M) : G (s,x)=f x := by
    dsimp only [G]
    rw [hψ₀ x hx,zero_smul,add_zero]
  have hgu (x : ℝ) (hx : x∈J) : g x∈U := by
    apply hThickU (ball_subset_thickening (mem_image_of_mem f hx) δU ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hgNear x hx).1.trans_lt (hBounds δU (min_le_left _ _))
  have hgw (x : ℝ) (hx : x∈M) : g x∈W := by
    apply hThickW (ball_subset_thickening (mem_image_of_mem f hx) δW ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hgNear x (hMJ hx)).1.trans_lt (hBounds δW ((min_le_right _ _).trans (min_le_left _ _)))
  have hgr (x : ℝ) (hx : x∈nearEnds) : g x∉closure D := by
    apply hThickR (ball_subset_thickening (mem_image_of_mem f hx) δR ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hgNear x hx.1).1.trans_lt (hBounds δR ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨G,hG,hGOutside,?_,?_,?_,?_⟩
  · intro x hx
    exact ⟨(hgNear x hx).1.trans (hημ.trans (min_le_left _ _)),
      (hgNear x hx).2.trans (hηScale ▸ min_le_left _ _)⟩
  · intro s
    have hMixed (x y : ℝ) (hx : x∈J) (hy : y∈J) (hAct : x∈T) (hOld : y∉T)
        (he : G (s.val,x)=G (s.val,y)) : x=y := by
      have hX := hCoreEq s.val x (Ioo_subset_Icc_self (hCore x hAct))
      by_cases hY : y∈Icc l r
      · exact (hSafe s).1 hx hy (hX.symm.trans (he.trans (hCoreEq s.val y hY)))
      have hD : F (s.val,x)∈D := hMoving s hAct
      have hR : g y∉closure D := hgr y ⟨hy,fun h => hY (Ioo_subset_Icc_self h)⟩
      exact False.elim (hR (subset_closure ((hX.symm.trans (he.trans (hStationaryEq s.val y hOld))) ▸ hD)))
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy he
      by_cases hX : x∈T <;> by_cases hY : y∈T
      · exact (hSafe s).1 hx hy
          ((hCoreEq s.val x (Ioo_subset_Icc_self (hCore x hX))).symm.trans
            (he.trans (hCoreEq s.val y (Ioo_subset_Icc_self (hCore y hY)))))
      · exact hMixed x y hx hy hX hY he
      · exact (hMixed y x hy hx hY hX he.symm).symm
      · exact hgSafe.1 hx hy
          ((hStationaryEq s.val x hX).symm.trans (he.trans (hStationaryEq s.val y hY)))
    · intro x hx
      by_cases h : x∈T
      · change G (s.val,x)∈U
        rw [hCoreEq s.val x (Ioo_subset_Icc_self (hCore x h))]
        exact (hSafe s).2.1 hx
      change G (s.val,x)∈U
      rw [hStationaryEq s.val x h]
      exact hgu x hx
    · intro x hx
      by_cases h : x∈T
      · have hEq : (fun y => G (s.val,y)) =ᶠ[𝓝 x] (fun y => F (s.val,y)) := by
          filter_upwards [isOpen_Ioo.mem_nhds (hCore x h)] with y hy
          exact hCoreEq s.val y (Ioo_subset_Icc_self hy)
        rw [hEq.deriv_eq]
        exact (hSafe s).2.2 x hx
      have hEq : (fun y => G (s.val,y)) =ᶠ[𝓝 x] g := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with y hy
        exact hStationaryEq s.val y hy
      rw [hEq.deriv_eq]
      exact hgSafe.2 x hx
  · intro s x hx
    change G (s.val,x)∈W
    by_cases h : x∈T
    · rw [hCoreEq s.val x (Ioo_subset_Icc_self (hCore x h))]
      exact hDW (hMoving s h)
    rw [hStationaryEq s.val x h]
    exact hgw x hx
  · intro x hx
    by_cases h : x∈T
    · rw [hCoreEq 1 x (Ioo_subset_Icc_self (hCore x h))]
      exact hFinal x hx
    have hL : L (G (1,x)) = (1-ψ x)*L (f x)+ψ x*L (F (1,x)) := by
      simp only [G,map_add,map_smul,map_sub,smul_eq_mul]
      ring
    rw [hL]
    exact hC (hOldValue x hx h) (hFinal x hx) (sub_nonneg.mpr (hψLe x)) (hψPos x) (sub_add_cancel _ _)

/-- Restore the original exterior germs and retain strict rail avoidance. -/
theorem exists_relative_rail_escape_gluing_with_separated_support
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) {A a l c d r b B ζ : ℝ}
    (hA : A<a) (hal : a<l) (hlc : l<c) (hcd : c<d) (hdr : d<r) (hrb : r<b) (hB : b<B)
    (hζ : 0<ζ)
    (hSimple : InjOn f (Icc A B)) (hReg : ∀ x∈Icc A B, deriv f x≠0)
    (U W D : Set ℂ) (hU : IsOpen U) (hW : IsOpen W) (hDW : D ⊆ W)
    (hOldU : f '' Icc A B ⊆ U) (hOldW : f '' Icc a b ⊆ W)
    (hRemote : f '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ)
    (L : ℂ →L[ℝ] ℝ) (θ : ℝ) (hOldBelow : ∀ x∈Icc A B, x ∉ Icc c d → L (f x)<θ) :
    let J := Icc A B
    let M := Icc a b
    let T := Icc c d
    ∃ η > (0 : ℝ), ∀ F : ℝ×ℝ → ℂ, ContDiff ℝ ∞ F →
      (∀ x∈J, ‖F (0,x)-f x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ η) →
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧
        MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x∈J, deriv (fun y => F (s.val,y)) x≠0) →
      (∀ s : unitInterval, MapsTo (fun x => F (s.val,x)) T D) →
      (∀ s x, x∉T → F (s,x)=F (0,x)) →
      (∀ x∈J, L (F (1,x))<θ) →
      ∃ G : ℝ×ℝ → ℂ, ContDiff ℝ ∞ G ∧
        (∀ s x, x∉M → G (s,x)=f x) ∧
        (∀ x∈J, ‖G (0,x)-f x‖ ≤ ζ ∧ ‖deriv (fun y => G (0,y)) x-deriv f x‖ ≤ ζ) ∧
        (∀ s : unitInterval, InjOn (fun x => G (s.val,x)) J ∧
          MapsTo (fun x => G (s.val,x)) J U ∧
          ∀ x∈J, deriv (fun y => G (s.val,y)) x≠0) ∧
        (∀ s : unitInterval, MapsTo (fun x => G (s.val,x)) M W) ∧
        ∀ x∈J, L (G (1,x))<θ :=
  exists_relative_rail_gluing_with_separated_support_preserving_convex_values f hf hA hal hlc hcd hdr hrb hB hζ hSimple hReg U W D hU hW hDW
    hOldU hOldW hRemote L (Iio θ) (convex_Iio θ) hOldBelow


end WP.Spectral.RelativeGeodesic

end RelativeRailEscapeGluingWithSeparatedSupport

noncomputable section SmoothRegularRailEscapeFromSeparatedCap

/-! Smoothly move the literal regular returning arc with a narrower
true support and an independent larger original tracking interval. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000

open Function Metric Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- The original returning arc itself supplies the phase for the actual
relative compact cut motion. Both original rail-crossing times and the
strict exterior collars are preserved in the input construction. -/
theorem exists_smooth_regular_rail_escape_from_separated_cap
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) {A a l c u v d r b B ζ : ℝ}
    (hAa : A<a) (hal : a<l) (hlc : l<c) (hcu : c<u) (huv : u<v) (hvd : v<d)
    (hdr : d<r) (hrb : r<b) (hbB : b<B) (hζ : 0<ζ)
    (hSimple : InjOn f (Icc A B)) (hReg : ∀ x∈Icc A B, deriv f x≠0)
    (U W D : Set ℂ) (hU : IsOpen U) (hW : IsOpen W) (hD : IsOpen D) (hDW : D ⊆ W) (hWV : W ⊆ U)
    (hOldU : f '' Icc A B ⊆ U) (hOldW : f '' Icc a b ⊆ W) (hOldD : f '' Icc c d ⊆ D)
    (hRemote : f '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ)
    (L : ℂ →L[ℝ] ℝ) (hL : Surjective L) (θ : ℝ)
    (hURail : L (f u)=θ) (hVRail : L (f v)=θ)
    (hAbove : ∀ x∈Ioo u v, θ<L (f x))
    (hBelow : ∀ x∈Icc A B, x∉Icc u v → L (f x)<θ)
    (hChord : segment ℝ (f v) (f u) ⊆ D)
    (hExterior : IsPreconnected (complexToPolygonPlane '' D)ᶜ ∧
      ¬ Bornology.IsBounded (complexToPolygonPlane '' D)ᶜ) :
    ∃ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F ∧
      (∀ s x, x∉Icc a b → F (s,x)=f x) ∧
      (∀ x∈Icc A B, ‖F (0,x)-f x‖ ≤ ζ ∧
        ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ ζ) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) (Icc A B) ∧
        (∀ x∈Icc A B, deriv (fun y => F (s.val,y)) x≠0) ∧
        MapsTo (fun x => F (s.val,x)) (Icc A B) U ∧
        MapsTo (fun x => F (s.val,x)) (Icc a b) W) ∧
      ∀ x∈Icc A B, L (F (1,x))<θ := by
  let J := Icc A B
  let T := Icc c d
  have hAu : A<u := by linarith
  have hvB : v<B := by linarith
  have hFeet : Icc u v ⊆ T := Icc_subset_Icc hcu.le hvd.le
  have hTJ : T ⊆ J := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨η,hη,hGlue⟩ := exists_relative_rail_escape_gluing_with_separated_support
    f hf hAa hal hlc (hcu.trans (huv.trans hvd)) hdr hrb hbB hζ hSimple hReg U W D hU hW hDW
    hOldU hOldW hRemote L θ (fun x hx hout => hBelow x hx (fun h => hout (hFeet h)))
  let σ := min ((u-c)/4) ((d-v)/4)
  have hσ : 0<σ := lt_min (by linarith) (by linarith)
  have hσU : 2*σ<u-c := by
    have h := min_le_left ((u-c)/4) ((d-v)/4)
    dsimp [σ]
    linarith
  have hσV : 2*σ<d-v := by
    have h := min_le_right ((u-c)/4) ((d-v)/4)
    dsimp [σ]
    linarith
  obtain ⟨k,t,δ,P,Q,hk,ht,hδ,hA,hU₀,hV₀,hB,hSize,hSlots,hGP,hQJ,hQT,hPolygon,
      hClose,_,_,hFootU,hFootV,hOut,hGap,hVelocity⟩ :=
    exists_timed_polygon_arc_of_regular_return_with_nested_margins f (hf.of_le (by simp))
      hAu huv hvB (half_pos hη) hη hSimple hReg L hL θ hURail hVRail hAbove hBelow
      U D hU hD hOldU hσ hTJ hFeet hOldD hChord hExterior
  let n := 3*k-1
  have hn : n+1=3*k := by dsimp [n]; omega
  have hnPos : 0<n := by omega
  have hT : t (n+1)=B := hn ▸ hB
  have hFirst : 1<Q.slots 0 := by rw [hSlots]; dsimp only; omega
  have hLast : Q.slots (P.size+2)<n := by rw [hSlots,hSize]; dsimp only; omega
  have hC : t (Q.slots 0)=u := by rw [hSlots]; simp [hU₀]
  have hE : t (Q.slots (P.size+2))=v := by
    rw [hSlots,hSize]
    change t (k+(k-2+2))=v
    rw [show k+(k-2+2)=2*k by omega,hV₀]
  obtain ⟨N,hN⟩ := hL 1
  have hN' : 0<L N := hN ▸ zero_lt_one
  obtain ⟨ρ,hρ,F,hSmall,hF,hNear,hFinal,_,_,hSafe,hTrack,hLeft,hRight,hStationary⟩ :=
    exists_smooth_timed_polygon_rail_escape_track_with_inner_support t ht n hnPos P hGP Q hFirst hLast
      hδ (half_pos hη) (fun j hj => (hGap j (by omega)).1) U D hU hD (hDW.trans hWV)
      (by simpa only [hA,hT] using hTJ) (fun j hj => (hGap j (by omega)).2) L N hN' θ (deriv f)
      (by simpa only [hC,hE] using hFeet)
      (by simpa only [hA,hT] using hQJ) hQT hPolygon
      (by rw [hC,hFootU,hURail]) (by rw [hE,hFootV,hVRail])
      (by simpa only [hA,hT,hC,hE] using hOut)
      (fun ρ hρ hsmall i hi x hx hx' => hVelocity ρ hρ hsmall i (by omega) x
        (by simpa only [hA,hT] using hx) hx')
  have hNear' (x : ℝ) (hx : x∈J) :
      ‖F (0,x)-f x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ η := by
    have h' := hNear x (by simpa only [hA,hT] using hx)
    refine ⟨(norm_sub_le_norm_sub_add_norm_sub (F (0,x)) (Q.arc x) (f x)).trans ?_,h'.2⟩
    linarith [h'.1,hClose x hx]
  have hStationary' (s x : ℝ) (hx : x∉T) : F (s,x)=F (0,x) := by
    by_cases hJ : x∈J
    · apply hStationary s x (by simpa only [hA,hT] using hJ)
      rw [hC,hE]
      by_cases hc : x<c
      · exact Or.inl (by linarith)
      · have hd : d<x := lt_of_not_ge (fun hd => hx ⟨le_of_not_gt hc,hd⟩)
        exact Or.inr (by linarith)
    have hLgap := (hGap 0 (by omega : 0<3*k)).1
    have hRgap := (hGap n (by omega : n<3*k)).1
    by_cases hx' : x<A
    · exact hLeft s x (by linarith)
    · have hRight' : B<x := lt_of_not_ge (fun h => hJ ⟨le_of_not_gt hx',h⟩)
      exact hRight s x (by linarith)
  obtain ⟨G,hG,hOutside,hCloseG,hSafeG,hNarrowG,hEndG⟩ := hGlue
    F hF hNear' (by simpa only [hA,hT] using hSafe) hTrack hStationary'
    (by simpa only [hA,hT] using hFinal)
  exact ⟨G,hG,hOutside,hCloseG,fun s => ⟨(hSafeG s).1,
    (hSafeG s).2.2,(hSafeG s).2.1,hNarrowG s⟩,hEndG⟩


/-- Move the actual regular arc to its target level in the inner sheet
while following the unaltered larger original tracking interval. -/
theorem exists_smooth_regular_terminal_level_from_separated_cap
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) {A a l c u v d r b B ζ : ℝ}
    (hAa : A<a) (hal : a<l) (hlc : l<c) (hcu : c<u) (huv : u<v) (hvd : v<d)
    (hdr : d<r) (hrb : r<b) (hbB : b<B) (hζ : 0<ζ)
    (hSimple : InjOn f (Icc A B)) (hReg : ∀ x∈Icc A B, deriv f x≠0)
    (U W D : Set ℂ) (hU : IsOpen U) (hW : IsOpen W) (hD : IsOpen D) (hDW : D ⊆ W) (hWV : W ⊆ U)
    (hOldU : f '' Icc A B ⊆ U) (hOldW : f '' Icc a b ⊆ W) (hOldD : f '' Icc c d ⊆ D)
    (hRemote : f '' (Icc A B \ Ioo l r) ⊆ (closure D)ᶜ)
    (θ : ℝ)
    (hFlatL : ∀ x ∈ Icc A u, (f x).im = θ) (hFlatR : ∀ x ∈ Icc v B, (f x).im = θ)
    (hAbove : ∀ x∈Ioo u v, θ < (f x).im)
    (hReA : (f A).re < (f u).re) (hReUV : (f u).re < (f v).re) (hReB : (f v).re < (f B).re)
    (hChord : segment ℝ (f v) (f u) ⊆ D)
    (hExterior : IsPreconnected (complexToPolygonPlane '' D)ᶜ ∧
      ¬ Bornology.IsBounded (complexToPolygonPlane '' D)ᶜ) :
    ∃ F : ℝ × ℝ → ℂ, ContDiff ℝ ∞ F ∧
      (∀ s x, x∉Icc a b → F (s,x)=f x) ∧
      (∀ x∈Icc A B, ‖F (0,x)-f x‖ ≤ ζ ∧
        ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ ζ) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) (Icc A B) ∧
        (∀ x∈Icc A B, deriv (fun y => F (s.val,y)) x≠0) ∧
        MapsTo (fun x => F (s.val,x)) (Icc A B) U ∧
        MapsTo (fun x => F (s.val,x)) (Icc a b) W) ∧
      ∀ x∈Icc A B, (F (1,x)).im = θ := by
  let J := Icc A B
  let T := Icc c d
  have hAu : A<u := by linarith
  have hvB : v<B := by linarith
  have hFeet : Icc u v ⊆ T := Icc_subset_Icc hcu.le hvd.le
  have hTJ : T ⊆ J := Icc_subset_Icc (by linarith) (by linarith)
  let L := Complex.imCLM
  have hOldFlat (x : ℝ) (hx : x ∈ J) (hOff : x ∉ T) : L (f x) ∈ ({θ} : Set ℝ) := by
    apply mem_singleton_iff.mpr
    rcases not_and_or.mp hOff with hl | hr
    · exact hFlatL x ⟨hx.1,(lt_of_not_ge hl).le.trans hcu.le⟩
    · exact hFlatR x ⟨hvd.le.trans (lt_of_not_ge hr).le,hx.2⟩
  obtain ⟨η,hη,hGlue⟩ := exists_relative_rail_gluing_with_separated_support_preserving_convex_values
    f hf hAa hal hlc (hcu.trans (huv.trans hvd)) hdr hrb hbB hζ hSimple hReg U W D hU hW hDW
    hOldU hOldW hRemote L {θ} (convex_singleton θ) hOldFlat
  let σ := min ((u-c)/4) ((d-v)/4)
  have hσ : 0<σ := lt_min (by linarith) (by linarith)
  have hσU : 2*σ<u-c := by
    have h := min_le_left ((u-c)/4) ((d-v)/4)
    dsimp [σ]
    linarith
  have hσV : 2*σ<d-v := by
    have h := min_le_right ((u-c)/4) ((d-v)/4)
    dsimp [σ]
    linarith
  obtain ⟨k,t,δ,P,Q,hk,ht,hδ,hA,hU₀,hV₀,hB,hSize,hSlots,hGP,hQJ,hQT,hPolygon,
      hClose,_,_,hFootU,hFootV,hOut,hGap,hVelocity⟩ :=
    exists_timed_polygon_arc_of_regular_return_with_level_tails_and_nested_sheets f (hf.of_le (by simp))
      hAu huv hvB (half_pos hη) hη hSimple hReg θ hFlatL hFlatR hAbove hReA hReUV hReB
      U D hU hD hOldU hσ hTJ hFeet hOldD hChord hExterior
  let n := 3*k-1
  have hn : n+1=3*k := by dsimp [n]; omega
  have hnPos : 0<n := by omega
  have hT : t (n+1)=B := hn ▸ hB
  have hFirst : 1<Q.slots 0 := by rw [hSlots]; dsimp only; omega
  have hLast : Q.slots (P.size+2)<n := by rw [hSlots,hSize]; dsimp only; omega
  have hC : t (Q.slots 0)=u := by rw [hSlots]; simp [hU₀]
  have hE : t (Q.slots (P.size+2))=v := by
    rw [hSlots,hSize]
    change t (k+(k-2+2))=v
    rw [show k+(k-2+2)=2*k by omega,hV₀]
  obtain ⟨ρ,hρ,F,hSmall,hF,hNear,hFinal,_,_,hSafe,hTrack,hLeft,hRight,hStationary⟩ :=
    exists_smooth_timed_polygon_terminal_level_track_with_inner_support t ht n hnPos P hGP Q hFirst hLast
      hδ (half_pos hη) (fun j hj => (hGap j (by omega)).1) U D hU hD (hDW.trans hWV)
      (by simpa only [hA,hT] using hTJ) (fun j hj => (hGap j (by omega)).2) θ (deriv f)
      (by simpa only [hC,hE] using hFeet)
      (by simpa only [hA,hT] using hQJ) hQT hPolygon
      (by simpa only [hA,hT,hC,hE] using hOut)
      (fun ρ hρ hsmall i hi x hx hx' => hVelocity ρ hρ hsmall i (by omega) x
        (by simpa only [hA,hT] using hx) hx')
  have hNear' (x : ℝ) (hx : x∈J) :
      ‖F (0,x)-f x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ η := by
    have h' := hNear x (by simpa only [hA,hT] using hx)
    refine ⟨(norm_sub_le_norm_sub_add_norm_sub (F (0,x)) (Q.arc x) (f x)).trans ?_,h'.2⟩
    linarith [h'.1,hClose x hx]
  have hStationary' (s x : ℝ) (hx : x∉T) : F (s,x)=F (0,x) := by
    by_cases hJ : x∈J
    · apply hStationary s x (by simpa only [hA,hT] using hJ)
      rw [hC,hE]
      by_cases hc : x<c
      · exact Or.inl (by linarith)
      · have hd : d<x := lt_of_not_ge (fun hd => hx ⟨le_of_not_gt hc,hd⟩)
        exact Or.inr (by linarith)
    have hLgap := (hGap 0 (by omega : 0<3*k)).1
    have hRgap := (hGap n (by omega : n<3*k)).1
    by_cases hx' : x<A
    · exact hLeft s x (by linarith)
    · have hRight' : B<x := lt_of_not_ge (fun h => hJ ⟨le_of_not_gt hx',h⟩)
      exact hRight s x (by linarith)
  obtain ⟨G,hG,hOutside,hCloseG,hSafeG,hNarrowG,hEndG⟩ := hGlue
    F hF hNear' (by simpa only [hA,hT] using hSafe) hTrack hStationary'
    (fun x hx => mem_singleton_iff.mpr (hFinal x ((hA.symm ▸ hT.symm ▸ hx))))
  exact ⟨G,hG,hOutside,hCloseG,fun s => ⟨(hSafeG s).1,
    (hSafeG s).2.2,(hSafeG s).2.1,hNarrowG s⟩,fun x hx => mem_singleton_iff.mp (hEndG x hx)⟩


end WP.Spectral.RelativeGeodesic

end SmoothRegularRailEscapeFromSeparatedCap
