import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponentArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistLocalComponent

/-! A finite-window exhaustion of the physical area of one actual waist
side. It can certify a large area on a side without recognizing the whole
surface or choosing coordinates on its moduli space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set MeasureTheory Metric ProbabilityTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.DeckPathBorel WP.V5.Local.WindowGroup WP.V5.Local.SamplingFamily

private theorem measurableSet_waistSideReachableInBall (R : ℝ) :
    MeasurableSet {p : (SurfaceGroup × PSL2) × (ℍ × ℍ) |
      waistSideReachableInBall p.1.1 p.1.2 R p.2.1 p.2.2} := by
  let P := (SurfaceGroup × PSL2) × (ℍ × ℍ)
  have hReach : MeasurableSet {p : P | ∃ g : PSL2, g ∈ p.1.1.val.group ∧
      dist UpperHalfPlane.I (g • p.2.2) ≤ R ∧ clearWaistChord p.1.1 p.1.2 p.2.1 (g • p.2.2)} :=
    measurableSet_exists_deck (fun p : P => p.1.1) measurable_fst.fst _
      ((isClosed_le
        (continuous_const.dist (continuous_snd.smul continuous_fst.snd.snd))
        continuous_const).measurableSet.inter
        (measurableSet_clearWaistChord.preimage
          (measurable_fst.fst.prodMk
            (measurable_fst.snd.fst.prodMk (measurable_snd.smul measurable_fst.snd.snd)))))
  exact ((isClosed_le (continuous_const.dist continuous_snd.fst) continuous_const).measurableSet).inter hReach

private def localWaistSideSection (Γ : SurfaceGroup) (a : PSL2) (x : ℍ) (R : ℝ) : Set ℍ :=
  dirichletDomain Γ ∩ {y | dist UpperHalfPlane.I y ≤ R ∧ waistSideReachableInBall Γ a R x y}

/-- Physical quotient area read in a finite ball: the Dirichlet transversal
keeps one copy when several lifts in the bounded region reach the side. -/
def localWaistSideArea (Γ : SurfaceGroup) (a : PSL2) (x : ℍ) (R : ℝ) : ℝ≥0∞ :=
  (volume : Measure ℍ) (localWaistSideSection Γ a x R)

theorem measurable_localWaistSideArea (R : ℝ) :
    Measurable (fun p : (SurfaceGroup × PSL2) × ℍ =>
      localWaistSideArea p.1.1 p.1.2 p.2 R) := by
  let P := (SurfaceGroup × PSL2) × ℍ
  have hDom : MeasurableSet {p : P × ℍ | p.2 ∈ dirichletDomain p.1.1.1} :=
    measurableSet_dirichletRelation.preimage (measurable_fst.fst.fst.prodMk measurable_snd)
  have hRoot : MeasurableSet {p : P × ℍ | dist UpperHalfPlane.I p.2 ≤ R} :=
    (isClosed_le (continuous_const.dist continuous_snd) continuous_const).measurableSet
  have hSide : MeasurableSet {p : P × ℍ | waistSideReachableInBall p.1.1.1 p.1.1.2 R p.1.2 p.2} :=
    (measurableSet_waistSideReachableInBall R).preimage
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.const P (volume : Measure ℍ))
    (hDom.inter (hRoot.inter hSide))

private theorem localWaistSideSection_mono (Γ : SurfaceGroup) (a : PSL2) (x : ℍ) :
    Monotone (localWaistSideSection Γ a x) := by
  intro R S h y hy
  obtain ⟨hDom, hy, hx, g, hg, hMove, hChord⟩ := hy
  exact ⟨hDom, hy.trans h, hx.trans h, g, hg, hMove.trans h, hChord⟩

theorem localWaistSideArea_mono (Γ : SurfaceGroup) (a : PSL2) (x : ℍ) :
    Monotone (localWaistSideArea Γ a x) :=
  fun _ _ h => measure_mono (localWaistSideSection_mono Γ a x h)

theorem localWaistSideArea_le (Γ : SurfaceGroup) (a : PSL2) (x : ℍ) (R : ℝ) :
    localWaistSideArea Γ a x R ≤ waistOpenSideArea Γ a x := by
  apply measure_mono
  rintro y ⟨hDom, _, _, g, hg, _, hChord⟩
  exact ⟨hDom, g, hg, hChord⟩

/-- Exhausting finite radii gives the physical area of the entire actual
side, including all its cusp tails. -/
theorem iSup_localWaistSideArea_eq (Γ : SurfaceGroup) (a : PSL2) (x : ℍ) :
    (⨆ m : ℕ, localWaistSideArea Γ a x m) = waistOpenSideArea Γ a x := by
  have hMono : Monotone (fun m : ℕ => localWaistSideSection Γ a x m) :=
    fun _ _ h => localWaistSideSection_mono Γ a x (Nat.cast_le.mpr h)
  have he : ⋃ m : ℕ, localWaistSideSection Γ a x m =
      dirichletDomain Γ ∩ {y | sameWaistSide Γ a x y} := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨m, hDom, _, _, g, hg, _, hChord⟩
      exact ⟨hDom, g, hg, hChord⟩
    · rintro ⟨hDom, g, hg, hChord⟩
      obtain ⟨m, hm⟩ := exists_nat_ge
        (max (dist UpperHalfPlane.I y) (max (dist UpperHalfPlane.I x) (dist UpperHalfPlane.I (g • y))))
      have hr := max_le_iff.mp hm
      have hs := max_le_iff.mp hr.2
      exact ⟨m, hDom, hr.1, hs.1, g, hg, hs.2, hChord⟩
  change (⨆ m : ℕ, (volume : Measure ℍ) (localWaistSideSection Γ a x m)) = _
  rw [← hMono.measure_iUnion, he]
  rfl

private theorem mem_dirichletDomain_agrees_of_fullWindow {Γ Δ : SurfaceGroup}
    (n : ℕ) (hWindow : actualFullWindow Γ n = actualFullWindow Δ n)
    (y : ℍ) (R : ℝ) (hy : dist UpperHalfPlane.I y ≤ R) (hR : 2 * R ≤ n) :
    y ∈ dirichletDomain Γ ↔ y ∈ dirichletDomain Δ := by
  have hShort (g : PSL2) (hb : ¬dirichletGood y g) : g ∈ window (n : ℝ) := by
    have hNear : dist UpperHalfPlane.I (g • y) ≤ R := by
      have h := le_of_not_gt (fun hh => hb (Or.inl hh))
      exact h.trans hy
    have hLast : dist (g • y) (g • UpperHalfPlane.I) ≤ R := by
      rw [(isometry_smul ℍ g).dist_eq, dist_comm]
      exact hy
    change dist UpperHalfPlane.I (g • UpperHalfPlane.I) ≤ n
    linarith only [hNear, hLast, hR, dist_triangle UpperHalfPlane.I (g • y) (g • UpperHalfPlane.I)]
  have hDeck (g : PSL2) (hb : ¬dirichletGood y g) :
      g ∈ Γ.val.group ↔ g ∈ Δ.val.group := by
    have hm : g ∈ (actualFullWindow Γ n).atoms ↔ g ∈ (actualFullWindow Δ n).atoms :=
      hWindow ▸ Iff.rfl
    simpa only [mem_actualFullWindow, (show displacement g ≤ n from hShort g hb), and_true] using hm
  change (∀ g : Deck Γ, dirichletGood y g.val) ↔ (∀ g : Deck Δ, dirichletGood y g.val)
  constructor
  · intro h g
    by_contra hg
    exact hg (h ⟨g.val, (hDeck g.val hg).mpr g.property⟩)
  · intro h g
    by_contra hg
    exact hg (h ⟨g.val, (hDeck g.val hg).mp g.property⟩)

/-- The local physical area depends on exactly the two sides' genuine
short deck motions, even when the same side continues far outside the ball. -/
theorem localWaistSideArea_agrees_of_fullWindow {Γ Δ : SurfaceGroup}
    (n : ℕ) (hWindow : actualFullWindow Γ n = actualFullWindow Δ n)
    (a : PSL2) (haΓ : a ∈ Γ.val.group) (haΔ : a ∈ Δ.val.group)
    (f : ℝ → ℍ) (hf : Isometry f) (P : ℝ) (hP : 0 < P)
    (hTrans : ∀ t, a • f t = f (t + P))
    (R₀ R : ℝ) (z₀ x : ℍ) (hz₀ : z₀ ∈ axisSet a) (hzR : dist UpperHalfPlane.I z₀ ≤ R₀)
    (hBudget : R₀ + R + P ≤ n) (hR : 2 * R ≤ n) :
    localWaistSideArea Γ a x R = localWaistSideArea Δ a x R := by
  apply congrArg (volume : Measure ℍ)
  ext y
  change (y ∈ dirichletDomain Γ ∧ dist UpperHalfPlane.I y ≤ R ∧
    waistSideReachableInBall Γ a R x y) ↔
    (y ∈ dirichletDomain Δ ∧ dist UpperHalfPlane.I y ≤ R ∧
      waistSideReachableInBall Δ a R x y)
  by_cases hy : dist UpperHalfPlane.I y ≤ R
  · rw [mem_dirichletDomain_agrees_of_fullWindow n hWindow y R hy hR,
      waistSideReachableInBall_agrees_of_fullWindow n hWindow a haΓ haΔ f hf P hP hTrans
        R₀ R z₀ x y hz₀ hzR hy hBudget hR]
  · simp only [hy, false_and, and_false]

/-- If both original sides have infinite area, one common finite cutoff
detects both areas above any prescribed finite threshold. -/
theorem two_infinite_waist_sides_detected_locally (Γ : SurfaceGroup) (a : PSL2) (x y : ℍ)
    (M : ℝ≥0∞) (hM : M < ⊤) (hx : waistOpenSideArea Γ a x = ⊤)
    (hy : waistOpenSideArea Γ a y = ⊤) :
    ∃ m : ℕ, M < localWaistSideArea Γ a x m ∧ M < localWaistSideArea Γ a y m := by
  have hFirst (z : ℍ) (hz : waistOpenSideArea Γ a z = ⊤) :
      ∃ m : ℕ, M < localWaistSideArea Γ a z m := by
    by_contra! h
    have hb : (⨆ m : ℕ, localWaistSideArea Γ a z m) ≤ M := iSup_le h
    rw [iSup_localWaistSideArea_eq, hz] at hb
    exact (not_le_of_gt hM) hb
  obtain ⟨u, hu⟩ := hFirst x hx
  obtain ⟨v, hv⟩ := hFirst y hy
  refine ⟨max u v, hu.trans_le (localWaistSideArea_mono Γ a x ?_),
      hv.trans_le (localWaistSideArea_mono Γ a y ?_)⟩
  · exact_mod_cast le_max_left u v
  · exact_mod_cast le_max_right u v

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
