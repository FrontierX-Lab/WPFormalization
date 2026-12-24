import Papers.WP.Proof.Critical.ShortConfigurationNetworkCW

noncomputable section
open Set Metric _root_.Topology
open scoped Topology
universe u

namespace WP.Topology.RelativeTwoCell

variable {X : Type u} [TopologicalSpace X] [T2Space X]
    (B : Set X) (f : (Fin 2 → ℝ) → X)
    (hf : ContinuousOn f (closedBall 0 1)) (hb : BijOn f (ball 0 1) Bᶜ)
    (hbd : MapsTo f (sphere 0 1) B)

include hf hbd in
/-- The open-cell inverse follows from the genuine compact closed parameter domain.
Boundary identifications are permitted. -/
theorem continuousOn_disk_open_inverse :
    ContinuousOn (hb.toPartialEquiv f (ball 0 1) Bᶜ).symm Bᶜ := by
  let e := hb.toPartialEquiv f (ball 0 1) Bᶜ
  apply PartialEquiv.continuousOn_symm_of_compact e (closedBall 0 1)
    (isCompact_closedBall 0 1) hf ball_subset_closedBall
  intro x hx ht
  by_contra hn
  change x ∉ ball (0 : Fin 2 → ℝ) 1 at hn
  change f x ∈ Bᶜ at ht
  have hxle : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hxge : 1 ≤ ‖x‖ := le_of_not_gt (by simpa only [mem_ball, dist_zero_right] using hn)
  have hs : x ∈ sphere 0 1 := by
    simpa only [mem_sphere, dist_zero_right] using le_antisymm hxle hxge
  exact ht (hbd hs)

/-- One actual relative 2-cell, with no artificial 0/1-cells and no Euler invariant.
The hypotheses are ordinary characteristic-map conditions, not an asserted CW model. -/
@[instance_reducible]
def compactDiskRelativeCW (hB : IsClosed B)
    (hcover : B ∪ f '' closedBall 0 1 = univ) : RelCWComplex (univ : Set X) B := by
  classical
  let index : ℕ → Type u := fun n => ULift.{u} (PLift (n = 2))
  let e := hb.toPartialEquiv f (ball 0 1) Bᶜ
  let maps : (n : ℕ) → index n → PartialEquiv (Fin n → ℝ) X := fun n i => by
    have hi : n = 2 := i.down.down
    subst n
    exact e
  have hm (n : ℕ) (i : index n) : n = 2 := i.down.down
  have hfinite (n : ℕ) : Finite (index n) := by dsimp [index]; infer_instance
  have hempty : ∀ᶠ n in Filter.atTop, IsEmpty (index n) := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact ⟨fun i => by have hi := hm n i; omega⟩
  have hsingle : Subsingleton (Σ n, index n) := by
    constructor
    rintro ⟨n, i⟩ ⟨m, j⟩
    have hn := hm n i
    have hm' := hm m j
    subst n
    subst m
    exact congrArg (Sigma.mk 2) (Subsingleton.elim i j)
  have himage : (⋃ n : ℕ, ⋃ i : index n, maps n i '' closedBall 0 1) =
      f '' closedBall 0 1 := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hn
      have h := hm n i
      subst n
      exact hi
    · intro x hx
      exact mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨⟨⟨rfl⟩⟩, hx⟩⟩
  apply RelCWComplex.mkFinite (univ : Set X) B index maps hempty hfinite
  · intro n i
    have hi := hm n i
    subst n
    rfl
  · intro n i
    have hi := hm n i
    subst n
    exact hf
  · intro n i
    have hi := hm n i
    subst n
    exact continuousOn_disk_open_inverse B f hf hb hbd
  · intro a _ b _ hab
    exact (hab (hsingle.elim a b)).elim
  · intro n i
    have hi := hm n i
    subst n
    change Disjoint (f '' ball 0 1) B
    rw [hb.image_eq]
    exact disjoint_compl_left
  · intro n i x hx
    have hi := hm n i
    subst n
    exact Or.inl (hbd hx)
  · exact hB
  · rw [himage]
    exact hcover

/-- The genuinely constructed relative cell family has one 2-cell and no other cells. -/
theorem compactDiskRelativeCW_cells (hB : IsClosed B)
    (hcover : B ∪ f '' closedBall 0 1 = univ) (n : ℕ) :
    (compactDiskRelativeCW B f hf hb hbd hB hcover).cell n =
      ULift.{u} (PLift (n = 2)) := rfl

/-- Finiteness belongs to the relative cell family; the base need not itself be a CW complex. -/
theorem compactDiskRelativeCW_finite (hB : IsClosed B)
    (hcover : B ∪ f '' closedBall 0 1 = univ) :
    @RelCWComplex.Finite X _ (univ : Set X) B
      (compactDiskRelativeCW B f hf hb hbd hB hcover) := by
  let _ : RelCWComplex (univ : Set X) B :=
    compactDiskRelativeCW B f hf hb hbd hB hcover
  refine { eventually_isEmpty_cell := ?_, finite_cell := ?_ }
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    change IsEmpty (ULift.{u} (PLift (n = 2)))
    exact ⟨fun i => by have hi := i.down.down; omega⟩
  · intro n
    change Finite (ULift.{u} (PLift (n = 2)))
    infer_instance

end WP.Topology.RelativeTwoCell
