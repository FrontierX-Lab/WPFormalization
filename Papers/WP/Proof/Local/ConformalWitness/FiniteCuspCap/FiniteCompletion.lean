import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.ClosedCenterDisk

noncomputable section
open Set Complex Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Literal gluing in the ALREADY constructed actual filled surface: original
truncation plus the finite family of actual closed cusp-coordinate disks. -/
def filledCompletion (K : Set (OrbitSurface Γ)) (F : Finset (ParabolicCuspClass Γ))
    (a : ℝ) (ha : a < fillRadius) : Set (FilledPoint Γ) :=
  oldPoint Γ '' K ∪ ⋃ c ∈ F, Set.range (closedCenterDisk Γ c a ha)

theorem filledCompletion_compact (K : Set (OrbitSurface Γ))
    (F : Finset (ParabolicCuspClass Γ)) (a : ℝ) (ha : a < fillRadius) (hK : IsCompact K) :
    IsCompact (filledCompletion Γ K F a ha) :=
  (hK.image (continuous_oldPoint Γ)).union
    (F.isCompact_biUnion fun c _ => isCompact_closedCenterDisk_range Γ c a ha)

/-- WHOLE original-point membership. No outside or additional tail is lost. -/
theorem oldPoint_mem_filledCompletion (K : Set (OrbitSurface Γ))
    (F : Finset (ParabolicCuspClass Γ)) (a : ℝ) (ha0 : 0 ≤ a) (ha : a < fillRadius)
    (p : OrbitSurface Γ) :
    oldPoint Γ p ∈ filledCompletion Γ K F a ha ↔
      p ∈ K ∨ ∃ c ∈ F, p ∈ classDiskMap Γ fillCut fillCut_pos c ''
        {w : PuncturedDisk fillRadius | ‖w.val‖ ≤ a} := by
  change (oldPoint Γ p ∈ oldPoint Γ '' K ∨
    oldPoint Γ p ∈ ⋃ c ∈ F, Set.range (closedCenterDisk Γ c a ha)) ↔ _
  simp only [Set.mem_iUnion]
  constructor
  · rintro (⟨x, hx, he⟩ | ⟨c, hc, hp⟩)
    · exact Or.inl ((Sum.inl_injective he) ▸ hx)
    · exact Or.inr ⟨c, hc, (oldPoint_mem_closedCenterDisk Γ c a ha0 ha p).mp hp⟩
  · rintro (hp | ⟨c, hc, hp⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨c, hc, (oldPoint_mem_closedCenterDisk Γ c a ha0 ha p).mpr hp⟩

/-- EXACT added centers: precisely the finite original cusp class list. -/
theorem newPoint_mem_filledCompletion (K : Set (OrbitSurface Γ))
    (F : Finset (ParabolicCuspClass Γ)) (a : ℝ) (ha0 : 0 ≤ a) (ha : a < fillRadius)
    (d : ParabolicCuspClass Γ) :
    newPoint Γ d ∈ filledCompletion Γ K F a ha ↔ d ∈ F := by
  change (newPoint Γ d ∈ oldPoint Γ '' K ∨
    newPoint Γ d ∈ ⋃ c ∈ F, Set.range (closedCenterDisk Γ c a ha)) ↔ _
  simp only [Set.mem_iUnion]
  constructor
  · rintro (⟨x, _, he⟩ | ⟨c, hc, hp⟩)
    · cases he
    · exact (newPoint_mem_closedCenterDisk Γ c d a ha0 ha).mp hp ▸ hc
  · intro hd
    exact Or.inr ⟨d, hd, (newPoint_mem_closedCenterDisk Γ d d a ha0 ha).mpr rfl⟩

@[simp] theorem filledCompletion_empty (K : Set (OrbitSurface Γ))
    (a : ℝ) (ha : a < fillRadius) :
    filledCompletion Γ K ∅ a ha = oldPoint Γ '' K := by
  simp [filledCompletion]

section Native
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint

local instance liftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance liftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) : IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

variable (Γ₀ : SurfaceGroup) (l : SL2Lift (Deck Γ₀))

/-- The ORIGINAL native compact truncation is used, through its genuine
point homeomorphism. No separate compact surface/measure is chosen. -/
def nativeCompletion (K : Set (WP.V5.Local.Representation.OrbitSurface Γ₀))
    (F : Finset (ParabolicCuspClass l.group)) (a : ℝ) (ha : a < fillRadius) :
    Set (NativeFilledPoint Γ₀ l) :=
  filledLiftHomeomorph Γ₀ l ''
    filledCompletion l.group ((liftHomeomorph Γ₀ l) ⁻¹' K) F a ha

theorem nativeCompletion_compact (K : Set (WP.V5.Local.Representation.OrbitSurface Γ₀))
    (F : Finset (ParabolicCuspClass l.group)) (a : ℝ) (ha : a < fillRadius)
    (hK : IsCompact K) : IsCompact (nativeCompletion Γ₀ l K F a ha) :=
  (filledCompletion_compact l.group _ F a ha
    ((liftHomeomorph Γ₀ l).isCompact_preimage.mpr hK)).image
      (filledLiftHomeomorph Γ₀ l).continuous

/-- The native completion is literally the transported finite gluing, on
ALL points; in particular the supplied original truncation is unchanged. -/
theorem oldPoint_mem_nativeCompletion (K : Set (WP.V5.Local.Representation.OrbitSurface Γ₀))
    (F : Finset (ParabolicCuspClass l.group)) (a : ℝ) (ha0 : 0 ≤ a) (ha : a < fillRadius)
    (p : WP.Geometry.HyperbolicModel.OrbitSurface l.group) :
    nativeOldPoint Γ₀ l (liftForward Γ₀ l p) ∈ nativeCompletion Γ₀ l K F a ha ↔
      liftForward Γ₀ l p ∈ K ∨ ∃ c ∈ F, p ∈ classDiskMap l.group fillCut fillCut_pos c ''
        {w : PuncturedDisk fillRadius | ‖w.val‖ ≤ a} := by
  have hpoint : nativeOldPoint Γ₀ l (liftForward Γ₀ l p) =
      filledLiftHomeomorph Γ₀ l (oldPoint l.group p) := rfl
  rw [hpoint]
  change (filledLiftHomeomorph Γ₀ l (oldPoint l.group p) ∈
    filledLiftHomeomorph Γ₀ l '' _) ↔ _
  constructor
  · rintro ⟨q, hq, hqp⟩
    have heq : q = oldPoint l.group p := (filledLiftHomeomorph Γ₀ l).injective hqp
    subst q
    exact (oldPoint_mem_filledCompletion l.group _ F a ha0 ha p).mp hq
  · intro hp
    exact ⟨oldPoint l.group p,
      (oldPoint_mem_filledCompletion l.group _ F a ha0 ha p).mpr hp, rfl⟩

theorem center_mem_nativeCompletion (K : Set (WP.V5.Local.Representation.OrbitSurface Γ₀))
    (F : Finset (ParabolicCuspClass l.group)) (a : ℝ) (ha0 : 0 ≤ a) (ha : a < fillRadius)
    (d : ParabolicCuspClass l.group) :
    (Sum.inr d : NativeFilledPoint Γ₀ l) ∈ nativeCompletion Γ₀ l K F a ha ↔ d ∈ F := by
  change (filledLiftHomeomorph Γ₀ l (newPoint l.group d) ∈
    filledLiftHomeomorph Γ₀ l '' _) ↔ _
  constructor
  · rintro ⟨q, hq, hqp⟩
    have heq : q = newPoint l.group d := (filledLiftHomeomorph Γ₀ l).injective hqp
    subst q
    exact (newPoint_mem_filledCompletion l.group _ F a ha0 ha d).mp hq
  · intro hd
    exact ⟨newPoint l.group d,
      (newPoint_mem_filledCompletion l.group _ F a ha0 ha d).mpr hd, rfl⟩

end Native
end WP.V5.Local.ConformalWitness.FiniteCuspCap
