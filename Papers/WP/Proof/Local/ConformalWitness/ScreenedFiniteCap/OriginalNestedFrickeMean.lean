import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalFixedFrickeMean

/-! The increasing X.3 screens use one sequence of original moduli subsets
and one choice of radii. Their fixed-screen bounds are uniform. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology
universe v w z

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.BorderedSource WP.V5.Local.FN
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.MeasuredGeometry
open WP.V5.Local.ParabolicMean WP.RandomGeometry WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.InvariantLaw

private theorem orientedFrickeScreenedSide_mono
    {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n) (Z : Set (Fin n))
    {σ τ : Set (TotalModuli S Z)} (hστ : σ ⊆ τ)
    {k : ℕ} {d d' L t t' : ℝ} (hd : d' ≤ d) (ht : t ≤ t') (p : WaistSideRoot)
    (h : frickeScreenedSide S Z σ k d L t p) : frickeScreenedSide S Z τ k d' L t' p := by
  obtain ⟨hp,hSimple,hSep,hL,hCusps,hArea,⟨ρ,hρ,hGroup⟩,hDepth⟩ := h
  refine ⟨hp,hSimple,hSep,⟨hd.trans hL.1,hL.2⟩,hCusps,hArea,⟨ρ,hστ hρ,hGroup⟩,?_⟩
  rintro ⟨g,hg,hg1,hgAx,hDist⟩
  apply hDepth
  refine ⟨g,hg,hg1,hgAx,hDist.trans_le ?_⟩
  gcongr

/-- Increasing the compact moduli screen, admitting shorter waists,
and opening cusp cutoffs all preserve the same unoriented class witnesses. -/
theorem intrinsicRootFrickeWaistCount_mono
    {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n) (Z : Set (Fin n))
    {σ τ : Set (TotalModuli S Z)} (hστ : σ ⊆ τ)
    {k : ℕ} {d d' L t t' B B' : ℝ} (hd : d' ≤ d) (ht : t ≤ t') (hB : B ≤ B')
    (Γ : SurfaceGroup) :
    intrinsicRootFrickeWaistCount S Z σ k d L t B Γ ≤
      intrinsicRootFrickeWaistCount S Z τ k d' L t' B' Γ := by
  apply (le_intrinsicRootFrickeWaistCount_iff S Z τ k d' L t' B' Γ _).mpr
  obtain ⟨a,ha,hPair⟩ := (le_intrinsicRootFrickeWaistCount_iff S Z σ k d L t B Γ _).mp le_rfl
  refine ⟨a,fun i => ?_,hPair⟩
  obtain ⟨hDisp,p,hp,hScreen⟩ := ha i
  refine ⟨hDisp.trans hB,p,hp,(intrinsicFrickeScreenedSide_iff_reflected S Z τ k d' L t' p).mpr ?_⟩
  rcases (intrinsicFrickeScreenedSide_iff_reflected S Z σ k d L t p).mp hScreen with h | h
  · exact Or.inl (orientedFrickeScreenedSide_mono S Z hστ hd ht p h)
  · exact Or.inr (orientedFrickeScreenedSide_mono S Z hστ hd ht (reflectedWaistSideRoot p) h)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- An increasing sequence of actual compact moduli screens gives nested
counts on the original limiting law and one uniform sharp expectation bound.
The retained window budgets can be chosen to diverge. -/
theorem actual_nested_fricke_screen_ball_mean
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsFiniteMeasure η]
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hpos : ∀ m, G.wpMeasure (gs m) (ns m) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hdens : Tendsto (fun m => cuspDensity (gs m) (ns m)) atTop (𝓝 lam))
    (hAnnealed : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (j : ℕ) {hst : WP.Stable 0 (j+3)}
    (ref : ClassicalWPTypeSource SB 0 (j+3) hst)
    (Z : Set (Fin (j+3))) (σ : ℕ → Set (TotalModuli ref.referencePeripheral Z))
    (hCompact : ∀ i, IsCompact (σ i)) (hσ : ∀ i, MeasurableSet (σ i))
    (hσMono : Monotone σ)
    (d t : ℕ → ℝ) (L : ℝ) (hd : ∀ i, 0 < d i) (hL : 0 ≤ L) (ht : ∀ i, 0 ≤ t i)
    (hdAnti : Antitone d) (htMono : Monotone t) :
    ∃ (D : ℕ → ℝ) (r : ℕ → ℝ≥0) (N : ℕ → CompactGHP → ℕ),
      (∀ i : ℕ, (i : ℝ) ≤ D i) ∧ (∀ i, (r i : ℝ) = D i + L + 2) ∧
      (∀ i, Measurable (N i)) ∧
      (∀ i Γ, N i (quotientBall C Γ (r i)) =
        intrinsicRootFrickeWaistCount ref.referencePeripheral Z (σ i) (j+2)
          (d i) L (t i) (2*D i+L) Γ) ∧
      (∀ Γ, Monotone (fun i => N i (quotientBall C Γ (r i)))) ∧
      (∀ i, (∫⁻ Γ, (N i (quotientBall C Γ (r i)) : ℝ≥0∞) ∂η) ≤
        ENNReal.ofReal (localFiniteCapArea j * ∫ x in 0..L, localCapWaistDensity P G lam j x)) := by
  have hStage (i : ℕ) := compact_actual_fricke_screen_retained_bound ref Z (σ i)
    (hCompact i) (j+2) (d i) L (t i) (hd i) (ht i)
  choose D₀ hD₀ hBound using hStage
  let D : ℕ → ℝ := Nat.rec (max 0 (D₀ 0))
    (fun i last => max last (max (i+1 : ℝ) (D₀ (i+1))))
  have hBase (i : ℕ) : D₀ i ≤ D i := by
    cases i with
    | zero => exact le_max_right _ _
    | succ i => exact (le_max_right _ _).trans (le_max_right _ _)
  have hBudget (i : ℕ) : (i : ℝ) ≤ D i := by
    cases i with
    | zero =>
      rw [Nat.cast_zero]
      exact le_max_left _ _
    | succ i =>
      rw [Nat.cast_succ]
      exact (le_max_left _ _).trans (le_max_right _ _)
  have hMono : Monotone D := monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have hEach (i : ℕ) := actual_intrinsic_fricke_screen_ball_mean_le T MI W0 S C η gs ns hs
    hpos hg lam hlam hdens hAnnealed j ref Z (σ i) (hσ i) (d i) L (t i) (D i) hL (ht i)
    ((hD₀ i).trans (hBase i)) (fun p hp x hx => (hBound i p hp x hx).trans (hBase i))
  choose r N hr hN hRead hMean using hEach
  refine ⟨D,r,N,hBudget,hr,hN,hRead,?_,hMean⟩
  intro Γ i i' hi
  change N i (quotientBall C Γ (r i)) ≤ N i' (quotientBall C Γ (r i'))
  rw [hRead,hRead]
  exact intrinsicRootFrickeWaistCount_mono ref.referencePeripheral Z (hσMono hi)
    (hdAnti hi) (htMono hi) (by linarith [hMono hi]) Γ

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
