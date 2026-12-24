import Papers.WP.Proof.Local.FilledNetPresmoothing

/-! Compactly supported metric cutoffs on balls of uniformly bounded
radius. No connectedness of an arbitrarily chosen resistance set is used. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology Manifold ContDiff Real

namespace WP.V5.Spectral.PlanarCutoffs.SphereNet

variable {X V : Type*} [MetricSpace X]

/-- At most one of the disjoint annuli can contain each selected center. -/
theorem annular_gap (o : X) (s : V → X) (B : Finset V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 4 * δ ≤ r ∧ r ≤ (8 * (B.card : ℝ) + 4) * δ ∧
      ∀ i ∈ B, 4 * δ ≤ |dist (s i) o - r| := by
  let R (k : ℕ) := (8 * (k : ℝ) + 4) * δ
  by_contra! h
  have he (k : Fin (B.card + 1)) : ∃ i : B, |dist (s i) o - R k.val| < 4 * δ := by
    have hk : (k.val : ℝ) ≤ B.card := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    obtain ⟨i,hi,hi'⟩ := h (R k.val)
      (mul_le_mul_of_nonneg_right (by simp) hδ.le)
      (mul_le_mul_of_nonneg_right (by linarith) hδ.le)
    exact ⟨⟨i,hi⟩,hi'⟩
  choose i hi using he
  have hlt {j k : Fin (B.card + 1)} (hj : j < k) : i j ≠ i k := by
    intro heq
    have h₁ := (abs_lt.mp (hi j)).2
    have h₂ := (abs_lt.mp (hi k)).1
    rw [heq] at h₁
    have hk : (j.val : ℝ) + 1 ≤ k.val := by
      exact_mod_cast (show j.val + 1 ≤ k.val from hj)
    unfold R at h₁ h₂
    nlinarith
  have hinj : Function.Injective i := by
    intro j k h
    rcases lt_trichotomy j k with h' | h' | h'
    · exact (hlt h' h).elim
    · exact h'
    · exact (hlt h' h.symm).elim
  simpa using Fintype.card_le_of_injective i hinj

/-- Only a bounded ball around the root is needed. The truncation
introduces no additional local Lipschitz cost. -/
theorem localize_cover (o : X) (s : V → X) (B : Finset V) {δ : ℝ} (hδ : 0 < δ)
    (F : X → ℝ) (K : V → NNReal) (hunit : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (hplateau : ∀ x ∈ ball o δ, F x = 1)
    (hzero : ∀ x, (∀ i ∈ B, 2 * δ ≤ dist x (s i)) → F x = 0)
    (hl : ∀ i, LipschitzOnWith (K i) F (ball (s i) δ)) :
    ∃ f : X → ℝ, (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ ball o δ, f x = 1) ∧
      (∀ x, (8 * (B.card : ℝ) + 4) * δ ≤ dist x o → f x = 0) ∧
      ∀ i, LipschitzOnWith (K i) f (ball (s i) δ) := by
  obtain ⟨r,hr,hbr,hgap⟩ := annular_gap o s B hδ
  let f := fun x => if dist x o < r then F x else 0
  have hz (x : X) (hx : |dist x o - r| ≤ 2 * δ) : F x = 0 := by
    apply hzero
    intro i hi
    have h1 := abs_dist_sub_le (s i) x o
    rw [dist_comm (s i) x] at h1
    have h2 := hgap i hi
    rcases le_abs.mp h2 with h | h <;> linarith [abs_le.mp h1, abs_le.mp hx]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x
    unfold f
    split
    · exact hunit x
    · simp
  · intro x hx
    rw [show f x = F x from ite_eq_left ((mem_ball.mp hx).trans (by linarith))]
    exact hplateau x hx
  · intro x hx
    exact ite_eq_right (not_lt.mpr (hbr.trans hx))
  · intro i
    by_cases h : dist (s i) o < r - δ
    · have he (x : X) (hx : x ∈ ball (s i) δ) : f x = F x :=
        ite_eq_left ((dist_triangle x (s i) o).trans_lt (by linarith [mem_ball.mp hx]))
      intro x hx y hy
      rw [he x hx, he y hy]
      exact hl i hx hy
    · have he (x : X) (hx : x ∈ ball (s i) δ) : f x = 0 := by
        unfold f
        split
        · rename_i h'
          apply hz
          have hd := dist_triangle (s i) x o
          rw [dist_comm (s i) x] at hd
          rw [abs_le]
          constructor <;> linarith [mem_ball.mp hx]
        · rfl
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [he x hx, he y hy, dist_self]
      positivity

open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

/-- A metric formulation on the actual root. Every point
needs a local Lipschitz cover. This allows transfer by a ball isometry. -/
def HasCoverCutoff (o : X) (δ R E : ℝ) : Prop :=
  ∃ (f : X → ℝ) (n : ℕ) (s : Fin n → X) (K : Fin n → NNReal),
    (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ ball o δ, f x = 1) ∧
    (∀ x, R ≤ dist x o → f x = 0) ∧
    (∀ x, ∃ i, x ∈ ball (s i) δ) ∧
    (∀ i, LipschitzOnWith (K i) f (ball (s i) δ)) ∧ ∑ i, (K i : ℝ) ^ 2 ≤ E

open _root_.Classical in
theorem cover_cutoff_of_resistance [Fintype V] {s : V → X} {δ : ℝ}
    (hδ : 0 < δ) (hs : IsNet δ s)
    (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    (hd : ∀ i, (graph δ s).degree i ≤ 2400)
    {c u : ℝ} (hc : 0 < c) (hu : 0 < Real.log u) (hcu : 24 ≤ c * Real.log u)
    {ρ : V} (hgood : ρ ∉ resistanceFailureVertices (graph δ s) c u)
    {o : X} (ho : dist o (s ρ) < δ) :
    HasCoverCutoff o δ ((8 * (c⁻¹ * u) + 4) * δ)
      ((4802 / δ) ^ 2 * (2 * ((4 / c) / Real.log u))) := by
  classical
  have hex : ∃ B : Finset V, (B.card : ℝ) ≤ c⁻¹ * u ∧
      ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance (graph δ s) ρ B := by
    by_contra hn
    exact hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  obtain ⟨B,hB,hr⟩ := hex
  obtain ⟨v,hv,hvB,hp,he⟩ := resistance_graph_plateau_of_log_budget 6 c u hc hu
    (by norm_num; exact hcu) (graph δ s) ρ B hr
  obtain ⟨F,L,K,_,hf,ha,hl,hE⟩ := interpolate hδ hs v hv hd
  have hplateau (x) (hx : x ∈ ball o δ) : F x = 1 := by
    apply ha x 1
    intro i hi
    apply hp
    apply graph_distance hδ hs hseg (m := 4) (by decide)
    have h₁ := dist_triangle (s ρ) o (s i)
    have h₂ := dist_triangle o x (s i)
    rw [dist_comm (s ρ) o] at h₁
    rw [dist_comm o x] at h₂
    norm_num
    linarith [mem_ball.mp hx]
  have hzero (x) (hx : ∀ i ∈ B, 2 * δ ≤ dist x (s i)) : F x = 0 :=
    ha x 0 fun i hi => hvB i (fun h => hi.not_ge (hx i h))
  obtain ⟨f,hfu,hfp,hfz,hfl⟩ :=
    localize_cover o s B hδ F K hf hplateau hzero hl
  let e := (Fintype.equivFin V).symm
  refine ⟨f,Fintype.card V,s ∘ e,K ∘ e,hfu,hfp,?_,?_,fun i => hfl (e i),?_⟩
  · intro x hx
    exact hfz x ((mul_le_mul_of_nonneg_right (by linarith) hδ.le).trans hx)
  · intro x
    obtain ⟨i,hi⟩ := hs.2 x
    exact ⟨e.symm i, by rw [Function.comp_apply, e.apply_symm_apply]; exact hi⟩
  · rw [show (∑ i, ((K ∘ e) i : ℝ) ^ 2) = ∑ i, (K i : ℝ) ^ 2 from
      e.sum_comp (fun i => (K i : ℝ) ^ 2), hE]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg _)

/-- A bound for the full area of exceptional roots, without choosing
a measurable family of nets or functions. -/
theorem bad_area_bound [Fintype V] {s : V → X} {δ : ℝ} (_hδ : 0 < δ)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hs : IsNet δ s)
    (hl : ∀ x, (δ / 4) ^ 2 ≤ μ.real (ball x (δ / 4)))
    (hu : ∀ x, μ.real (ball x δ) ≤ 6 * δ ^ 2)
    (B : Finset V) {b : ℝ} (hb : 0 ≤ b)
    (hB : (B.card : ℝ) ≤ b * Fintype.card V) :
    μ.real (⋃ i ∈ B, ball (s i) δ) ≤ 96 * b * μ.real univ := by
  calc
    _ ≤ ∑ i ∈ B, μ.real (ball (s i) δ) :=
      measureReal_biUnion_finset_le B (fun i => ball (s i) δ)
    _ ≤ ∑ _i ∈ B, 6 * δ ^ 2 := Finset.sum_le_sum fun _ _ => hu _
    _ = B.card * (6 * δ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (b * Fintype.card V) * (6 * δ ^ 2) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = 96 * b * (Fintype.card V * (δ / 4) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (net_card_bound hs hl) (by positivity)

open _root_.Classical in
theorem finite_good_area [Fintype V] {s : V → X} {δ : ℝ} (hδ : 0 < δ)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hs : IsNet δ s)
    (hl : ∀ x, (δ / 4) ^ 2 ≤ μ.real (ball x (δ / 4)))
    (hu : ∀ x, μ.real (ball x δ) ≤ 6 * δ ^ 2)
    (hd : ∀ i, (graph δ s).degree i ≤ 2400)
    (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    {c u : ℝ} (hc : 0 < c) (hu' : 1 < u) (hcu : 24 ≤ c * Real.log u)
    (hB : ((resistanceFailureVertices (graph δ s) c u).card : ℝ≥0∞) ≤
      ENNReal.ofReal (c⁻¹ * resistanceFailureRate u) * (Fintype.card V : ℝ≥0∞)) :
    ∃ B : Set X, IsOpen B ∧ μ.real B ≤ 96 * (c⁻¹ * resistanceFailureRate u) * μ.real univ ∧
      ∀ o ∉ B, HasCoverCutoff o δ ((8 * (c⁻¹ * u) + 4) * δ)
        ((4802 / δ) ^ 2 * (2 * ((4 / c) / Real.log u))) := by
  let I := resistanceFailureVertices (graph δ s) c u
  have hp := Real.log_pos hu'
  have hu0 : 0 < u := by linarith
  have hb : 0 ≤ c⁻¹ * resistanceFailureRate u := by unfold resistanceFailureRate; positivity
  have hb' : (I.card : ℝ) ≤ c⁻¹ * resistanceFailureRate u * Fintype.card V := by
    have hh := ENNReal.toReal_mono (by finiteness) hB
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at hh
  refine ⟨⋃ i ∈ I, ball (s i) δ, isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball,
    bad_area_bound hδ hs hl hu I hb hb', ?_⟩
  intro o ho
  obtain ⟨i,hi⟩ := hs.2 o
  have hgood : i ∉ I := fun h => ho (mem_iUnion₂.mpr ⟨i,h,hi⟩)
  exact cover_cutoff_of_resistance hδ hs hseg hd hc hp hcu hgood hi

end WP.V5.Spectral.PlanarCutoffs.SphereNet

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity
open SphereNet

open private actual_net_bounds NetBounds from Papers.WP.Proof.Local.FilledNetPresmoothing

open _root_.Classical in
/-- The same radius and constants work for every root of every labelled filling
of sphere type. The estimate is for the full smooth area measure. -/
theorem actual_filled_good_area :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
    ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n)
      (root : FilledPoint C.lift.group),
      let X := sourcePointed C root
      let _ : MetricSpace X := X.metric
      Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0) →
      CompactSpace X ∧ BallBounds X δ ∧
      ∀ u : ℝ, 1 < u → 24 ≤ c * Real.log u →
        ∃ B : Set X, IsOpen B ∧ X.measure.real B ≤
          96 * (c⁻¹ * resistanceFailureRate u) * X.measure.real univ ∧
        ∀ o ∉ B, HasCoverCutoff o δ ((8 * (c⁻¹ * u) + 4) * δ)
          ((4802 / δ) ^ 2 * (2 * ((4 / c) / Real.log u))) := by
  obtain ⟨δ, c, hδ, hc, hdata⟩ := actual_net_bounds
  refine ⟨δ,c,hδ,hc,?_⟩
  intro Γ n C root X _metric hS
  let _ : MeasurableSpace X := borel _
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨hcomp, hseg, hvol, hcount⟩ := hdata Γ n C root
  refine ⟨hcomp,hvol,?_⟩
  intro u hu hcu
  obtain ⟨F, hs⟩ := exists_net X hδ
  have hl (x) := (hvol x (δ / 4) (by positivity) (by linarith)).1
  have hd := degree_bound hδ hs hl (fun x => (hvol x _ (by positivity) le_rfl).2)
  exact finite_good_area hδ hs hl (fun x => (hvol x δ hδ (by linarith)).2)
    hd hseg hc hu hcu (hcount hS F _ hs u hu.le)

end WP.V5.Spectral.PlanarCutoffs
