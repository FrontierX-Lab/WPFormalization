import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningProof
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates

/-! Assemble the actual terminal placement of the M.1 interface from an
initial smooth ambient motion and successive compressions in shrinking
neighborhoods. The covering lift supplies the annulus seams. The colors
follow from the support of the compressions and local connectedness away
from the limiting curves and collapsed points. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ContDiff ENNReal MatrixGroups Manifold Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

private theorem CompactCutIsotopy.preservesDomain (A : CompactCutIsotopy Γ C) (t : ℝ)
    (x : OrbitSurface Γ) : x ∈ imageDomain Γ C ↔ A.map t x ∈ imageDomain Γ C := by
  obtain ⟨K, _, hK, hFix⟩ := A.supported
  by_cases hx : x ∈ K
  · have hAx : A.map t x ∈ K := by
      by_contra hn
      have he := hFix t (A.map t x) hn
      have he' := (A.map t).injective he
      apply hn
      rwa [he']
    exact iff_of_true (interior_subset (hK hx)) (interior_subset (hK hAx))
  · rw [hFix t x hx]

def CompactCutIsotopy.restrict (A : CompactCutIsotopy Γ C) (t : ℝ) : Space Γ C ≃ₜ Space Γ C :=
  (A.map t).subtype (A.preservesDomain t)

theorem CompactCutIsotopy.imageSide_eq (A : CompactCutIsotopy Γ C) (D : Set (Space Γ C)) :
    A.imageSide D = A.restrict 1 '' D := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
    exact ⟨y, hy, Subtype.ext hxy⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, mem_image_of_mem _ hy, rfl⟩

theorem CompactCutIsotopy.frontier_imageSide (A : CompactCutIsotopy Γ C)
    (D : Set (Space Γ C)) :
    frontier (A.imageSide D) = A.restrict 1 '' frontier D := by
  rw [A.imageSide_eq, (A.restrict 1).image_frontier]

def CompactCutIsotopy.loopTrace (A : CompactCutIsotopy Γ C) (f : ClosedLoop (Space Γ C)) :
    C(unitInterval × unitInterval, OrbitSurface Γ) :=
  ⟨fun p => A.map p.1.val (f.map p.2).val,
    A.smooth.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (f.map.continuous.comp continuous_snd)))⟩

def CompactCutIsotopy.baseTrace (A : CompactCutIsotopy Γ C) (f : ClosedLoop (Space Γ C)) :
    C(unitInterval, OrbitSurface Γ) :=
  ⟨fun t => A.loopTrace f (t, 0),
    (A.loopTrace f).continuous.comp (continuous_id.prodMk continuous_const)⟩

private theorem continuous_fermiPoint (r s : ℝ → ℝ) (hr : Continuous r) (hs : Continuous s) :
    Continuous (fun t => fermiPoint (r t) (s t)) :=
  fermiChart.symm.continuous.comp (hr.prodMk hs)

private theorem continuous_logHeightPoint (r s : ℝ → ℝ) (hr : Continuous r)
    (hs : Continuous s) : Continuous (fun t => logHeightPoint (r t) (s t)) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  convert (Complex.continuous_ofReal.comp hs).add
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp hr)).mul
      (continuous_const : Continuous (fun _ : ℝ => Complex.I))) using 1
  ext t : 1
  apply Complex.ext <;> simp [logHeightPoint, -Complex.ofReal_exp]

private theorem StraighteningTrace.continuous_initialPoint (A : StraighteningTrace) :
    Continuous A.initialPoint := by
  cases A with
  | axial c ell _ _ =>
    exact continuous_fermiPoint _ _ c.radial_smooth.continuous
      (continuous_const.mul c.longitudinal_smooth.continuous)
  | cusp c _ _ =>
    exact continuous_logHeightPoint _ _ c.radial_smooth.continuous
      c.longitudinal_smooth.continuous
  | contractible c _ _ _ _ =>
    exact continuous_logHeightPoint _ _ c.radial_smooth.continuous
      c.longitudinal_smooth.continuous

private theorem StraighteningTrace.continuous_terminalPoint (A : StraighteningTrace) (k : ℕ) :
    Continuous (A.terminalPoint k) := by
  have hLinear (c : LiftedCurve) : Continuous c.linearLongitudinal := by
    unfold LiftedCurve.linearLongitudinal
    fun_prop
  cases A with
  | axial c ell _ _ =>
    exact continuous_fermiPoint _ _ continuous_const (continuous_const.mul (hLinear c))
  | cusp c _ _ => exact continuous_logHeightPoint _ _ continuous_const (hLinear c)
  | contractible c q _ _ _ =>
    exact continuous_logHeightPoint _ _
      (q k).radial_smooth.continuous (q k).longitudinal_smooth.continuous

private theorem StraighteningTrace.initial_endpoints (A : StraighteningTrace) :
    A.initialPoint 1 = A.coordinatePoint (A.initialCurve.radial 0)
      (A.initialCurve.longitudinal 0 + A.initialCurve.displacement) := by
  unfold initialPoint
  rw [← A.initialCurve.radial_closed, LiftedCurve.displacement]
  congr 1
  ring

/-- The lift of the entire moving loop is determined by the initial
coordinate curve. Its terminal coordinate curve is identified by the
lift of the time path at one point of the loop. -/
def StraighteningAnnulus.of_framed_endpoints
    {n : ℕ} (f : Fin n → ClosedLoop (Space Γ C))
    (motion : ℕ → CompactCutIsotopy Γ C) (trace : Fin n → StraighteningTrace)
    (frame : Fin n → SL(2, ℝ)) (deck : Fin n → Γ)
    (hDeck : ∀ i r s,
      (deck i : SL(2, ℝ)) • (frame i • (trace i).coordinatePoint r s) =
        frame i • (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement))
    (hInitial : ∀ (i : Fin n) (t : unitInterval),
      OrbitSurface.projection Γ (frame i • (trace i).initialPoint t.val) = ((f i).map t).val)
    (hTerminal : ∀ (k : ℕ) (i : Fin n) (t : unitInterval),
      OrbitSurface.projection Γ (frame i • (trace i).terminalPoint k t.val) =
        (motion k).map 1 ((f i).map t).val)
    (hAnchor : ∀ (k : ℕ) (i : Fin n),
      (OrbitSurface.projection_isCoveringMap Γ).liftPath ((motion k).baseTrace (f i))
          (frame i • (trace i).initialPoint 0)
          (by
            change (motion k).map 0 ((f i).map 0).val = _
            rw [(motion k).start, Homeomorph.refl_apply]
            exact (hInitial i 0).symm)
          1 = frame i • (trace i).terminalPoint k 0) :
    StraighteningAnnulus f motion := by
  let cov := OrbitSurface.projection_isCoveringMap Γ
  let F (i : Fin n) : C(unitInterval, ℍ) :=
    ⟨fun t => frame i • (trace i).initialPoint t.val,
      (isometry_smul ℍ (frame i)).continuous.comp
        ((trace i).continuous_initialPoint.comp continuous_subtype_val)⟩
  let G (k : ℕ) (i : Fin n) : C(unitInterval, ℍ) :=
    ⟨fun t => frame i • (trace i).terminalPoint k t.val,
      (isometry_smul ℍ (frame i)).continuous.comp
        (((trace i).continuous_terminalPoint k).comp continuous_subtype_val)⟩
  have hStart (k : ℕ) (i : Fin n) (t : unitInterval) :
      (motion k).loopTrace (f i) (0, t) = OrbitSurface.projection Γ (F i t) := by
    change (motion k).map 0 ((f i).map t).val = _
    rw [(motion k).start, Homeomorph.refl_apply]
    exact (hInitial i t).symm
  let K (k : ℕ) (i : Fin n) :=
    cov.liftHomotopy ((motion k).loopTrace (f i)) (F i) (hStart k i)
  have hProj (k : ℕ) (i : Fin n) (t s : unitInterval) :
      OrbitSurface.projection Γ (K k i (t, s)) = (motion k).loopTrace (f i) (t, s) :=
    congrFun (cov.liftHomotopy_lifts _ _ _) (t, s)
  have hZero (k : ℕ) (i : Fin n) (s : unitInterval) : K k i (0, s) = F i s :=
    cov.liftHomotopy_zero _ _ _ s
  refine ⟨trace, frame, deck, hDeck, K, hProj, ?_, hZero,
    fun k i => (trace i).affineTerminalCurve k,
    fun k i => (trace i).affineTerminalCurve_model k, ?_⟩
  · intro k i t
    suffices (fun t : unitInterval => K k i (t, 1)) =
        (fun t : unitInterval => (deck i : SL(2, ℝ)) • K k i (t, 0)) from congrFun this t
    have hProjected : OrbitSurface.projection Γ ∘ (fun t : unitInterval => K k i (t, 1)) =
        OrbitSurface.projection Γ ∘
          (fun t : unitInterval => (deck i : SL(2, ℝ)) • K k i (t, 0)) := by
      funext t
      change OrbitSurface.projection Γ (K k i (t, 1)) =
        OrbitSurface.projection Γ ((deck i) • K k i (t, 0))
      rw [OrbitSurface.projection_smul Γ (deck i), hProj, hProj]
      change (motion k).map t.val ((f i).map 1).val = (motion k).map t.val ((f i).map 0).val
      rw [(f i).closed]
    apply cov.eq_of_comp_eq
      ((K k i).continuous.comp (continuous_id.prodMk continuous_const))
      ((isometry_smul ℍ (deck i : SL(2, ℝ))).continuous.comp
        ((K k i).continuous.comp (continuous_id.prodMk continuous_const)))
      hProjected 0
    change K k i (0, 1) = (deck i : SL(2, ℝ)) • K k i (0, 0)
    rw [hZero, hZero]
    change frame i • (trace i).initialPoint 1 =
      (deck i : SL(2, ℝ)) • (frame i • (trace i).initialPoint 0)
    rw [(trace i).initial_endpoints, StraighteningTrace.initialPoint]
    exact (hDeck i _ _).symm
  · intro k i t
    let base := cov.liftPath ((motion k).baseTrace (f i)) (F i 0) (hStart k i 0)
    have hBase : (fun t : unitInterval => K k i (t, 0)) = base := by
      have hProjected : OrbitSurface.projection Γ ∘ (fun t : unitInterval => K k i (t, 0)) =
          OrbitSurface.projection Γ ∘ base := by
        funext t
        have hb := congrFun (cov.liftPath_lifts ((motion k).baseTrace (f i))
          (F i 0) (hStart k i 0)) t
        exact (hProj k i t 0).trans hb.symm
      apply cov.eq_of_comp_eq
        ((K k i).continuous.comp (continuous_id.prodMk continuous_const)) base.continuous
        hProjected 0
      change K k i (0, 0) = base 0
      rw [hZero]
      exact (cov.liftPath_zero _ _ _).symm
    suffices (fun t : unitInterval => K k i (1, t)) = G k i from congrFun this t
    have hProjected : OrbitSurface.projection Γ ∘ (fun t : unitInterval => K k i (1, t)) =
        OrbitSurface.projection Γ ∘ G k i := by
      funext t
      exact (hProj k i 1 t).trans (hTerminal k i t).symm
    apply cov.eq_of_comp_eq
      ((K k i).continuous.comp (continuous_const.prodMk continuous_id)) (G k i).continuous
      hProjected 0
    exact (congrFun hBase 1).trans (hAnchor k i)

private theorem locallyStableColors_of_shrinking {X : Type*} [TopologicalSpace X]
    {side U : ℕ → Set X} {ignored walls : Set X}
    (hClosed : ∀ n, IsClosed (U n))
    (hFront : ∀ n, frontier (side n) ⊆ U n)
    (hLimit : (⋂ n, U n) ⊆ walls ∪ ignored)
    (hStable : ∀ n k, n ≤ k → ∀ x ∉ U n, x ∈ side k ↔ x ∈ side n)
    (hConn : ∀ x ∉ walls, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Disjoint V walls ∧
      IsPreconnected (V \ ignored)) :
    LocallyStableColors side ignored walls := by
  classical
  let pos := interior (eventualSide side)
  let neg := interior ((eventualSide side)ᶜ)
  have hPos : pos ⊆ eventualSide side := interior_subset
  have hNeg : neg ⊆ (eventualSide side)ᶜ := interior_subset
  have hPolarity : (walls ∪ ignored)ᶜ ⊆ pos ∪ neg := by
    intro x hx
    have hNot : x ∉ ⋂ n, U n := fun h => hx (hLimit h)
    obtain ⟨n, hn⟩ : ∃ n, x ∉ U n := by
      simpa only [Set.mem_iInter, not_forall] using hNot
    have hAgreement (y : X) (hy : y ∉ U n) :
        y ∈ eventualSide side ↔ y ∈ side n := by
      constructor
      · intro h
        obtain ⟨k, hk, hk'⟩ := (h.and (eventually_ge_atTop n)).exists
        exact (hStable n k hk' y hy).1 hk
      · intro h
        exact (eventually_ge_atTop n).mono fun k hk => (hStable n k hk y hy).2 h
    have hc : x ∈ (frontier (side n))ᶜ := fun h => hn (hFront n h)
    rw [compl_frontier_eq_union_interior] at hc
    rcases hc with hInside | hOutside
    · left
      refine interior_maximal ?_ (isOpen_interior.inter (hClosed n).isOpen_compl) ⟨hInside, hn⟩
      intro y hy
      exact (hAgreement y hy.2).2 (interior_subset hy.1)
    · right
      refine interior_maximal ?_ (isOpen_interior.inter (hClosed n).isOpen_compl) ⟨hOutside, hn⟩
      intro y hy
      exact fun h => interior_subset hy.1 ((hAgreement y hy.2).1 h)
  intro x hx
  obtain ⟨V, hV, hxV, hNoWall, hcV⟩ := hConn x hx
  have hxPosNeg : V \ ignored ⊆ pos ∪ neg := by
    intro y hy
    exact hPolarity (fun h => h.elim (disjoint_left.mp hNoWall hy.1) hy.2)
  refine ⟨V, hV, hxV, ?_⟩
  rcases hcV.subset_or_subset isOpen_interior isOpen_interior
      (disjoint_left.mpr fun _ hp hn => hNeg hn (hPos hp)) hxPosNeg with hp | hn
  · exact Or.inl (hp.trans hPos)
  · exact Or.inr (disjoint_left.mpr fun _ hy h => hNeg (hn hy) h)

def CompactCutIsotopy.followedBy (A B : CompactCutIsotopy Γ C) : CompactCutIsotopy Γ C where
  map t := (A.map t).trans (B.map t)
  start := by
    rw [A.start, B.start]
    apply Homeomorph.ext
    intro x
    rfl
  smooth := by exact B.smooth.comp (contMDiff_fst.prodMk A.smooth)
  smooth_inverse t := by exact (A.smooth_inverse t).comp (B.smooth_inverse t)
  supported := by
    obtain ⟨K, hKc, hK, hFixK⟩ := A.supported
    obtain ⟨L, hLc, hL, hFixL⟩ := B.supported
    refine ⟨K ∪ L, hKc.union hLc, union_subset hK hL, ?_⟩
    intro t x hx
    change B.map t (A.map t x) = x
    rw [hFixK t x (fun h => hx (Or.inl h)), hFixL t x (fun h => hx (Or.inr h))]

def CompactCutIsotopy.iterate (A : CompactCutIsotopy Γ C) (step : ℕ → CompactCutIsotopy Γ C) :
    ℕ → CompactCutIsotopy Γ C
  | 0 => A
  | n + 1 => (A.iterate step n).followedBy (step n)

theorem CompactCutIsotopy.followedBy_imageSide (A B : CompactCutIsotopy Γ C)
    (D : Set (Space Γ C)) : (A.followedBy B).imageSide D = B.imageSide (A.imageSide D) := by
  simp only [CompactCutIsotopy.imageSide_eq, Set.image_image]
  rfl

private theorem mem_imageSide_of_fixed (A : CompactCutIsotopy Γ C)
    (D : Set (Space Γ C)) {x : Space Γ C} (hx : A.restrict 1 x = x) :
    x ∈ A.imageSide D ↔ x ∈ D := by
  rw [A.imageSide_eq]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [(A.restrict 1).injective (hyx.trans hx.symm)] at hy
  · exact fun hxD => ⟨x, hxD, hx⟩

theorem CompactCutIsotopy.iterate_labels_stable (A : CompactCutIsotopy Γ C)
    (step : ℕ → CompactCutIsotopy Γ C) (D : Set (Space Γ C)) (U : ℕ → Set (Space Γ C))
    (hAntitone : Antitone U)
    (hFixed : ∀ n x, x ∉ U n → (step n).restrict 1 x = x) :
    ∀ n k, n ≤ k → ∀ x ∉ U n,
      x ∈ (A.iterate step k).imageSide D ↔ x ∈ (A.iterate step n).imageSide D := by
  intro n k hnk
  induction k, hnk using Nat.le_induction with
  | base => simp
  | succ k hnk ih =>
    intro x hx
    have hk : x ∉ U k := fun h => hx (hAntitone hnk h)
    rw [CompactCutIsotopy.iterate, CompactCutIsotopy.followedBy_imageSide,
      mem_imageSide_of_fixed (step k) _ (hFixed k x hk)]
    exact ih x hx

/-- The exact terminal assembly from a sequence of physical placements
with stabilized colors outside nested closed neighborhoods. -/
def CutTerminalPlacement.of_stable_motion
    {n : ℕ} (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C))
    (walls ignored : Set (Space Γ C))
    (hOldFrontier : frontier D = ⋃ i, (f i).trace)
    (motion : ℕ → CompactCutIsotopy Γ C) (annuli : StraighteningAnnulus f motion)
    (U : ℕ → Set (Space Γ C)) (hAntitone : Antitone U)
    (hClosed : ∀ n, IsClosed (U n))
    (hLimit : (⋂ n, U n) = walls ∪ ignored)
    (hNull : canonicalArea Γ C (walls ∪ ignored) = 0)
    (hIgnoredClosed : IsClosed ignored)
    (hIgnoredDenseCompl : Dense ignoredᶜ)
    (hConn : ∀ x ∉ walls, ∃ V : Set (Space Γ C), IsOpen V ∧ x ∈ V ∧
      Disjoint V walls ∧ IsPreconnected (V \ ignored))
    (hStable : ∀ n k, n ≤ k → ∀ x ∉ U n, x ∈ (motion k).imageSide D ↔ x ∈ (motion n).imageSide D)
    (hEnds : ∀ k i, (motion k).restrict 1 '' (f i).trace ⊆ U k) :
    CutTerminalPlacement D f walls := by
  have hFront (k : ℕ) : frontier ((motion k).imageSide D) ⊆ U k := by
    rw [CompactCutIsotopy.frontier_imageSide, hOldFrontier]
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨i, hy⟩ := Set.mem_iUnion.mp hy
    exact hEnds k i (mem_image_of_mem _ hy)
  have hContain (k : ℕ) : walls ∪ ignored ⊆ U k := by
    rw [← hLimit]
    exact iInter_subset _ k
  exact {
    motion := motion
    annuli := annuli
    remnants := ignored
    remnants_closed := hIgnoredClosed
    remnants_dense_compl := hIgnoredDenseCompl
    local_colors := locallyStableColors_of_shrinking hClosed hFront hLimit.subset hStable hConn
    neighborhoods := U
    decreasing := hAntitone
    measurable := fun n => (hClosed n).measurableSet
    null_intersection := hLimit.symm ▸ hNull
    contains_walls := fun k => subset_union_left.trans (hContain k)
    contains_remnants := fun k => subset_union_right.trans (hContain k)
    labels_stable := hStable
  }

/-- Restrict an initial ambient placement and its successive compressions
to the actual convex cut. The support of each compression fixes the
colors outside its neighborhood, including when the ignored set has
punctures. -/
def CutTerminalPlacement.of_shrinking_motion
    {n : ℕ} (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C))
    (walls ignored : Set (Space Γ C))
    (hOldFrontier : frontier D = ⋃ i, (f i).trace)
    (A : CompactCutIsotopy Γ C) (step : ℕ → CompactCutIsotopy Γ C)
    (annuli : StraighteningAnnulus f (A.iterate step))
    (U : ℕ → Set (Space Γ C)) (hAntitone : Antitone U)
    (hClosed : ∀ n, IsClosed (U n))
    (hLimit : (⋂ n, U n) = walls ∪ ignored)
    (hNull : canonicalArea Γ C (walls ∪ ignored) = 0)
    (hIgnoredClosed : IsClosed ignored)
    (hIgnoredDenseCompl : Dense ignoredᶜ)
    (hConn : ∀ x ∉ walls, ∃ V : Set (Space Γ C), IsOpen V ∧ x ∈ V ∧
      Disjoint V walls ∧ IsPreconnected (V \ ignored))
    (hFixed : ∀ n x, x ∉ U n → (step n).restrict 1 x = x)
    (hEnds : ∀ k i, (A.iterate step k).restrict 1 '' (f i).trace ⊆ U k) :
    CutTerminalPlacement D f walls := by
  exact CutTerminalPlacement.of_stable_motion D f walls ignored hOldFrontier (A.iterate step) annuli
    U hAntitone hClosed hLimit hNull hIgnoredClosed hIgnoredDenseCompl hConn
    (A.iterate_labels_stable step D U hAntitone hFixed) hEnds

private def CompactCutIsotopy.coverMotion (A : CompactCutIsotopy Γ C) :
    C(unitInterval × ℍ, OrbitSurface Γ) :=
  ⟨fun p => A.map p.1.val (OrbitSurface.projection Γ p.2),
    A.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((OrbitSurface.continuous_projection Γ).comp continuous_snd))⟩

private theorem CompactCutIsotopy.coverMotion_zero (A : CompactCutIsotopy Γ C) (z : ℍ) :
    A.coverMotion (0, z) = OrbitSurface.projection Γ z := by
  change A.map 0 (OrbitSurface.projection Γ z) = _
  rw [A.start, Homeomorph.refl_apply]
  rfl

/-- Lift the whole ambient motion through the actual quotient, starting
at the identity on the upper half plane. -/
def CompactCutIsotopy.coverLift (A : CompactCutIsotopy Γ C) :
    C(unitInterval × ℍ, ℍ) :=
  (OrbitSurface.projection_isCoveringMap Γ).liftHomotopy A.coverMotion
    (ContinuousMap.id ℍ) A.coverMotion_zero

@[simp] theorem CompactCutIsotopy.coverLift_zero (A : CompactCutIsotopy Γ C) (z : ℍ) :
    A.coverLift (0, z) = z :=
  (OrbitSurface.projection_isCoveringMap Γ).liftHomotopy_zero _ _ _ z

theorem CompactCutIsotopy.coverLift_projected (A : CompactCutIsotopy Γ C)
    (t : unitInterval) (z : ℍ) :
    OrbitSurface.projection Γ (A.coverLift (t, z)) = A.map t.val (OrbitSurface.projection Γ z) :=
  congrFun ((OrbitSurface.projection_isCoveringMap Γ).liftHomotopy_lifts _ _ _) (t, z)

/-- The ambient lift starting at the identity commutes with each deck transformation. -/
theorem CompactCutIsotopy.coverLift_smul (A : CompactCutIsotopy Γ C)
    (t : unitInterval) (γ : Γ) (z : ℍ) :
    A.coverLift (t, γ • z) = γ • A.coverLift (t, z) := by
  let p := OrbitSurface.projection Γ
  let f := fun t : unitInterval => A.coverLift (t, γ • z)
  let g := fun t : unitInterval => γ • A.coverLift (t, z)
  have h : p ∘ f = p ∘ g := by
    funext s
    change OrbitSurface.projection Γ (A.coverLift (s, γ • z)) =
      OrbitSurface.projection Γ (γ • A.coverLift (s, z))
    rw [OrbitSurface.projection_smul, A.coverLift_projected, A.coverLift_projected,
      OrbitSurface.projection_smul]
  have hEq := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const))
    ((continuous_const_smul γ).comp
      (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const))) h 0
      (by dsimp [f, g]; simp)
  exact congrFun hEq t

private theorem CompactCutIsotopy.smooth_coverLiftAt (A : CompactCutIsotopy Γ C)
    (t : unitInterval) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (fun z : ℍ => A.coverLift (t, z)) := by
  intro z
  let a := A.coverLift (t, z)
  let l := OrbitSurface.localInverse Γ a
  have ha : a ∈ l.target :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target
  have hq : OrbitSurface.projection Γ a ∈ l.source := by
    simpa only [l, OrbitSurface.localInverse_symm] using l.map_target ha
  have hP : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (OrbitSurface.projection Γ) :=
    fun z => (real_contMDiffAt_of_complex (OrbitSurface.analytic_projection Γ z)).of_le le_top
  have hComp : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
      (fun x : ℍ => A.map t.val (OrbitSurface.projection Γ x)) :=
    A.smooth.comp (contMDiff_const.prodMk hP)
  have hl := (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ a hq)).of_le
    (show (⊤ : ℕ∞) ≤ ω from le_top)
  have hAt : OrbitSurface.projection Γ a =
      A.map t.val (OrbitSurface.projection Γ z) := A.coverLift_projected t z
  rw [hAt] at hl
  have hS := hl.comp z (hComp z)
  apply hS.congr_of_eventuallyEq
  have hNear : ∀ᶠ x in 𝓝 z, A.coverLift (t, x) ∈ l.target :=
    (A.coverLift.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
      (l.open_target.mem_nhds ha)
  filter_upwards [hNear] with x hx
  change A.coverLift (t, x) = l (A.map t.val (OrbitSurface.projection Γ x))
  rw [← A.coverLift_projected]
  simpa only [l, OrbitSurface.localInverse_symm] using (l.right_inv hx).symm

/-- The actual covering lift is smooth in upper half-plane coordinates
at each point and each time. -/
theorem CompactCutIsotopy.smooth_coverLift_plane (A : CompactCutIsotopy Γ C)
    (t : unitInterval) (z : ℍ) :
    ContDiffAt ℝ ∞ (fun w : ℂ => (A.coverLift (t, UpperHalfPlane.ofComplex w) : ℂ)) (z : ℂ) := by
  have hCoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) ((↑) : ℍ → ℂ) :=
    fun h => (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe h)).of_le le_top
  have hz := (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiffAt_ofComplex z.im_pos)).of_le
    (show (⊤ : ℕ∞) ≤ ω from le_top)
  exact ((hCoe.comp (A.smooth_coverLiftAt t)).contMDiffAt.comp (z : ℂ) hz).contDiffAt

private theorem smooth_fermi_point {r s : ℝ → ℝ} (hr : ContDiff ℝ 1 r)
    (hs : ContDiff ℝ 1 s) :
    ContDiff ℝ 1 (fun t => (fermiPoint (r t) (s t) : ℂ)) := by
  change ContDiff ℝ 1 (fun t => (⟨Real.exp (s t) * Real.sinh (r t) / Real.cosh (r t),
    Real.exp (s t) / Real.cosh (r t)⟩ : ℂ))
  have hDen := Real.contDiff_cosh.comp hr
  have hNonzero (t : ℝ) : Real.cosh (r t) ≠ 0 := (Real.cosh_pos _).ne'
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((((Real.contDiff_exp.comp hs).mul (Real.contDiff_sinh.comp hr)).div hDen hNonzero).prodMk
      ((Real.contDiff_exp.comp hs).div hDen hNonzero))

private theorem smooth_log_height_point {r s : ℝ → ℝ} (hr : ContDiff ℝ 1 r)
    (hs : ContDiff ℝ 1 s) :
    ContDiff ℝ 1 (fun t => (logHeightPoint (r t) (s t) : ℂ)) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hs.prodMk (Real.contDiff_exp.comp hr))

private theorem StraighteningTrace.smooth_initialPoint (A : StraighteningTrace) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 A.initialPoint := by
  have h : ContDiff ℝ 1 (fun t => (A.initialPoint t : ℂ)) := by
    cases A with
    | axial c ell _ _ =>
      exact smooth_fermi_point c.radial_smooth (contDiff_const.mul c.longitudinal_smooth)
    | cusp c _ _ | contractible c _ _ _ _ =>
      exact smooth_log_height_point c.radial_smooth c.longitudinal_smooth
  intro t
  have hUpper := (real_contMDiffAt_of_complex
    (UpperHalfPlane.contMDiffAt_ofComplex (A.initialPoint t).im_pos)).of_le
      (show (1 : ℕ∞ω) ≤ ω from le_top)
  convert hUpper.comp t h.contMDiff.contMDiffAt using 1
  funext s
  exact (UpperHalfPlane.ofComplex_apply (A.initialPoint s)).symm

/-- Coordinates along the lift of the terminal motion in the frame of a
component. Its free longitudinal coordinate is inherited from the motion. -/
def CompactCutIsotopy.terminalPath (A : CompactCutIsotopy Γ C)
    (P : SL(2, ℝ)) (tr : StraighteningTrace) (t : ℝ) : ℍ :=
  P⁻¹ • A.coverLift (1, P • tr.initialPoint t)

/-- A terminal lift in a separated component of a curve's preimage is
determined at the level of components by any one point on the path.
There is no choice of a parametrization or a marked longitudinal phase. -/
theorem CompactCutIsotopy.terminalPath_mapsTo_of_component
    (A : CompactCutIsotopy Γ C) (P : SL(2, ℝ)) (tr : StraighteningTrace)
    {L U : Set ℍ} (hL : IsClosed L) (hU : IsOpen U) (hLU : L ⊆ U)
    (hComponent : ∀ x ∈ U, OrbitSurface.projection Γ (P • x) ∈
      (fun w : ℍ => OrbitSurface.projection Γ (P • w)) '' L → x ∈ L)
    (hImage : ∀ t ∈ Icc (0 : ℝ) 1, A.map 1 (OrbitSurface.projection Γ (P • tr.initialPoint t)) ∈
      (fun w : ℍ => OrbitSurface.projection Γ (P • w)) '' L)
    (hPoint : ∃ t ∈ Icc (0 : ℝ) 1, A.terminalPath P tr t ∈ L) :
    MapsTo (A.terminalPath P tr) (Icc 0 1) L := by
  let p : unitInterval → ℍ := fun t => A.terminalPath P tr t.val
  have hp : Continuous p :=
    (continuous_const_smul _).comp (A.coverLift.continuous.comp
      (continuous_const.prodMk ((continuous_const_smul _).comp
        (tr.continuous_initialPoint.comp continuous_subtype_val))))
  have hProj (t : unitInterval) :
      OrbitSurface.projection Γ (P • p t) ∈
        (fun w : ℍ => OrbitSurface.projection Γ (P • w)) '' L := by
    simp only [p, terminalPath, smul_inv_smul, A.coverLift_projected]
    exact hImage t.val t.property
  have hEq : p ⁻¹' L = p ⁻¹' U :=
    Subset.antisymm (preimage_mono hLU) fun t ht => hComponent _ ht (hProj t)
  have hClopen : IsClopen (p ⁻¹' L) :=
    ⟨hL.preimage hp, hEq.symm ▸ hU.preimage hp⟩
  obtain ⟨t, ht, hpt⟩ := hPoint
  have hAll := hClopen.eq_univ ⟨⟨t, ht⟩, hpt⟩
  intro t ht
  have hMem : (⟨t, ht⟩ : unitInterval) ∈ p ⁻¹' L := hAll.symm ▸ mem_univ _
  exact hMem

private theorem CompactCutIsotopy.smooth_terminalPath (A : CompactCutIsotopy Γ C)
    (P : SL(2, ℝ)) (tr : StraighteningTrace) :
    ContDiff ℝ 1 (fun t => (A.terminalPath P tr t : ℂ)) := by
  have hAction (g : SL(2, ℝ)) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun z : ℍ => g • z) :=
    fun z => (real_contMDiffAt_of_complex
      (UpperHalfPlane.contMDiff_smul
        (g := Matrix.SpecialLinearGroup.mapGL ℝ g) (by simp) z)).of_le le_top
  have hCoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ((↑) : ℍ → ℂ) :=
    fun z => (real_contMDiffAt_of_complex (UpperHalfPlane.contMDiff_coe z)).of_le le_top
  have hLift := (A.smooth_coverLiftAt 1).of_le (by norm_num : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  exact (hCoe.comp ((hAction P⁻¹).comp
    (hLift.comp ((hAction P).comp tr.smooth_initialPoint)))).contDiff

/-- Use the actual ambient lift. The terminal paths are in the coordinate
models, with their given parametrizations and no affine phase constraint. -/
def StraighteningAnnulus.of_actual_endpoints
    {n : ℕ} (f : Fin n → ClosedLoop (Space Γ C))
    (motion : ℕ → CompactCutIsotopy Γ C) (trace : Fin n → StraighteningTrace)
    (frame : Fin n → SL(2, ℝ)) (deck : Fin n → Γ)
    (hDeck : ∀ i r s,
      (deck i : SL(2, ℝ)) • (frame i • (trace i).coordinatePoint r s) =
        frame i • (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement))
    (hInitial : ∀ (i : Fin n) (t : unitInterval),
      OrbitSurface.projection Γ (frame i • (trace i).initialPoint t.val) = ((f i).map t).val)
    (terminal : ℕ → Fin n → LiftedCurve)
    (hModel : ∀ k i, (trace i).IsTerminalCurve k (terminal k i))
    (hEnd : ∀ k i (t : unitInterval),
      (motion k).coverLift (1, frame i • (trace i).initialPoint t.val) =
        frame i • (trace i).curvePoint (terminal k i) t.val) : StraighteningAnnulus f motion := by
  let F (i : Fin n) (t : unitInterval) := frame i • (trace i).initialPoint t.val
  let L (k : ℕ) (i : Fin n) : C(unitInterval × unitInterval, ℍ) :=
    ⟨fun p => (motion k).coverLift (p.1, F i p.2),
      (motion k).coverLift.continuous.comp (continuous_fst.prodMk
        ((continuous_const_smul _).comp
          ((trace i).continuous_initialPoint.comp continuous_subtype_val) |>.comp continuous_snd))⟩
  refine ⟨trace, frame, deck, hDeck, L, ?_, ?_, ?_, terminal, hModel, hEnd⟩
  · intro k i t s
    change OrbitSurface.projection Γ ((motion k).coverLift (t, F i s)) = _
    rw [(motion k).coverLift_projected, hInitial]
  · intro k i t
    have he : F i 1 = (deck i : SL(2, ℝ)) • F i 0 := by
      change frame i • (trace i).initialPoint 1 = _
      rw [(trace i).initial_endpoints]
      exact (hDeck i _ _).symm
    change (motion k).coverLift (t, F i 1) = (deck i : SL(2, ℝ)) • (motion k).coverLift (t, F i 0)
    rw [he]
    exact (motion k).coverLift_smul t (deck i) (F i 0)
  · intro k i t
    exact (motion k).coverLift_zero (F i t)

private theorem StraighteningTrace.exists_terminalCurve_of_image
    (tr : StraighteningTrace) (k : ℕ) (p : ℝ → ℍ)
    (hp : ContDiff ℝ 1 (fun t => (p t : ℂ)))
    (hImage : match tr with
      | .axial _ ell R _ => MapsTo p (Icc 0 1) (range fun s => fermiPoint (R k) (ell * s))
      | .cusp _ R _ => MapsTo p (Icc 0 1) (range (logHeightPoint (R k)))
      | .contractible _ terminal _ _ _ =>
        ∀ t ∈ Icc (0 : ℝ) 1, p t = tr.curvePoint (terminal k) t) :
    ∃ q : LiftedCurve, tr.IsTerminalCurve k q ∧
      ∀ t ∈ Icc (0 : ℝ) 1, p t = tr.curvePoint q t := by
  cases tr with
  | axial c ell R hR =>
    by_cases hE : ell = 0
    · let tr : StraighteningTrace := .axial c ell R hR
      refine ⟨tr.affineTerminalCurve k, tr.affineTerminalCurve_model k, ?_⟩
      intro t ht
      obtain ⟨u, hu⟩ := hImage ht
      simpa [hE, tr, curvePoint, coordinatePoint, affineTerminalCurve] using hu.symm
    · let angle (t : ℝ) := (Real.log (p t).im + Real.log (Real.cosh (R k))) / ell
      have hIm : ContDiff ℝ 1 (fun t => (p t).im) := Complex.imCLM.contDiff.comp hp
      have hAngle : ContDiff ℝ 1 angle :=
        ((hIm.log (fun t => (p t).im_ne_zero)).add contDiff_const).div_const _
      refine ⟨⟨fun _ => R k, angle, contDiff_const, hAngle, rfl⟩, ?_, ?_⟩
      · exact fun _ _ => rfl
      · intro t ht
        obtain ⟨u, hu⟩ := hImage ht
        change p t = fermiPoint (R k) (ell * angle t)
        have ha : ell * angle t = ell * u := by
          change ell * ((Real.log (p t).im + Real.log (Real.cosh (R k))) / ell) = _
          rw [← hu, mul_div_cancel₀ _ hE]
          change Real.log (Real.exp (ell * u) / Real.cosh (R k)) +
            Real.log (Real.cosh (R k)) = ell * u
          rw [Real.log_div (Real.exp_ne_zero _) (Real.cosh_pos _).ne', Real.log_exp]
          ring
        rw [ha]
        exact hu.symm
  | cusp c R hR =>
    let horizontal (t : ℝ) := (p t).re
    have hHorizontal : ContDiff ℝ 1 horizontal := Complex.reCLM.contDiff.comp hp
    refine ⟨⟨fun _ => R k, horizontal, contDiff_const, hHorizontal, rfl⟩, ?_, ?_⟩
    · exact fun _ _ => rfl
    · intro t ht
      obtain ⟨u, hu⟩ := hImage ht
      change p t = logHeightPoint (R k) (p t).re
      rw [← hu]
      rfl
  | contractible c terminal hClosed hTerminal hShrink =>
    exact ⟨terminal k, rfl, hImage⟩

/-- Build coherent lifted annuli from the terminal images in their
covering components. Axial and parabolic endpoint parameters are read
off the actual motion, while a shrinking contractible path is retained. -/
def StraighteningAnnulus.of_terminal_images
    {n : ℕ} (f : Fin n → ClosedLoop (Space Γ C))
    (motion : ℕ → CompactCutIsotopy Γ C) (trace : Fin n → StraighteningTrace)
    (frame : Fin n → SL(2, ℝ)) (deck : Fin n → Γ)
    (hDeck : ∀ i r s,
      (deck i : SL(2, ℝ)) • (frame i • (trace i).coordinatePoint r s) =
        frame i • (trace i).coordinatePoint r (s + (trace i).initialCurve.displacement))
    (hInitial : ∀ (i : Fin n) (t : unitInterval),
      OrbitSurface.projection Γ (frame i • (trace i).initialPoint t.val) = ((f i).map t).val)
    (hImages : ∀ k i, match trace i with
      | .axial _ ell R _ => MapsTo ((motion k).terminalPath (frame i) (trace i))
          (Icc 0 1) (range fun s => fermiPoint (R k) (ell * s))
      | .cusp _ R _ => MapsTo ((motion k).terminalPath (frame i) (trace i))
          (Icc 0 1) (range (logHeightPoint (R k)))
      | .contractible _ terminal _ _ _ =>
        ∀ t ∈ Icc (0 : ℝ) 1, (motion k).terminalPath (frame i) (trace i) t =
          (trace i).curvePoint (terminal k) t) :
    StraighteningAnnulus f motion := by
  have hCurve (k : ℕ) (i : Fin n) :=
    (trace i).exists_terminalCurve_of_image k ((motion k).terminalPath (frame i) (trace i))
      ((motion k).smooth_terminalPath (frame i) (trace i)) (hImages k i)
  choose q hModel hEnd using hCurve
  refine .of_actual_endpoints f motion trace frame deck hDeck hInitial q hModel ?_
  intro k i t
  have h := congrArg (fun z : ℍ => frame i • z) (hEnd k i t.val t.property)
  simpa only [CompactCutIsotopy.terminalPath, smul_inv_smul] using h

theorem CompactCutIsotopy.coverLift_followedBy (A B : CompactCutIsotopy Γ C)
    (t : unitInterval) (z : ℍ) :
    (A.followedBy B).coverLift (t, z) = B.coverLift (t, A.coverLift (t, z)) := by
  let L : C(unitInterval × ℍ, ℍ) :=
    ⟨fun p => B.coverLift (p.1, A.coverLift p),
      B.coverLift.continuous.comp (continuous_fst.prodMk A.coverLift.continuous)⟩
  let cov := OrbitSurface.projection_isCoveringMap Γ
  have hEq : L = (A.followedBy B).coverLift := by
    apply (cov.eq_liftHomotopy_iff' (A.followedBy B).coverMotion_zero L).mpr
    constructor
    · funext p
      change OrbitSurface.projection Γ (B.coverLift (p.1, A.coverLift p)) =
        B.map p.1.val (A.map p.1.val (OrbitSurface.projection Γ p.2))
      rcases p with ⟨t, z⟩
      rw [B.coverLift_projected, A.coverLift_projected]
    · intro p
      change B.coverLift (0, A.coverLift (0, p)) = p
      simp only [coverLift_zero]
  exact congrArg (fun L : C(unitInterval × ℍ, ℍ) => L (t, z)) hEq.symm

/-- The lift of the moving starting point of a loop is the restriction
of the ambient lift. -/
theorem CompactCutIsotopy.liftPath_baseTrace_eq_coverLift (A : CompactCutIsotopy Γ C)
    (f : ClosedLoop (Space Γ C)) (z : ℍ)
    (hZ : OrbitSurface.projection Γ z = (f.map 0).val) :
    (OrbitSurface.projection_isCoveringMap Γ).liftPath (A.baseTrace f) z
        (by
          change A.map 0 (f.map 0).val = _
          rwa [A.start, Homeomorph.refl_apply, eq_comm])
      1 = A.coverLift (1, z) := by
  let cov := OrbitSurface.projection_isCoveringMap Γ
  let p := cov.liftPath (A.baseTrace f) z
    (by
      change A.map 0 (f.map 0).val = _
      rwa [A.start, Homeomorph.refl_apply, eq_comm])
  have hProj : OrbitSurface.projection Γ ∘ p =
      OrbitSurface.projection Γ ∘ (fun t : unitInterval => A.coverLift (t, z)) := by
    rw [show OrbitSurface.projection Γ ∘ p = A.baseTrace f from cov.liftPath_lifts _ _ _]
    funext t
    change A.map t.val (f.map 0).val = OrbitSurface.projection Γ (A.coverLift (t, z))
    rw [A.coverLift_projected, hZ]
  have he : (p : unitInterval → ℍ) = fun t : unitInterval => A.coverLift (t, z) := by
    apply cov.eq_of_comp_eq p.continuous
      (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const)) hProj 0
    change p 0 = A.coverLift (0, z)
    rw [A.coverLift_zero]
    exact cov.liftPath_zero _ _ _
  exact congrFun he 1

/-- Each compression transports the lifted basepoint from its previous
terminal coordinate. The initial framing is the only basepoint choice. -/
theorem CompactCutIsotopy.iterated_lift_endpoint (A : CompactCutIsotopy Γ C)
    (step : ℕ → CompactCutIsotopy Γ C) (x : ℍ) (endpoints : ℕ → ℍ)
    (hFirst : A.coverLift (1, x) = endpoints 0)
    (hStep : ∀ n, (step n).coverLift (1, endpoints n) = endpoints (n + 1)) :
    ∀ n, (A.iterate step n).coverLift (1, x) = endpoints n := by
  intro n
  induction n with
  | zero => exact hFirst
  | succ n ih =>
    rw [CompactCutIsotopy.iterate, CompactCutIsotopy.coverLift_followedBy, ih, hStep]

end WP.Spectral.RelativeGeodesic
