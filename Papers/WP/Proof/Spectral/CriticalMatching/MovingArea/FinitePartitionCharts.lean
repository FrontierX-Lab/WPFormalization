import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MovingArea
open Set MeasureTheory Metric
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups Topology

/-- A fixed finite Borel refinement. Its pieces have no parameter-dependent
selection or measure weights. -/
def orderedPiece {X : Type*} {m : ℕ} (K : Set X) (U : Fin m → Set X) (i : Fin m) : Set X :=
  (K ∩ U i) \ (⋃ j : Fin m, if j < i then U j else ∅)

theorem orderedPiece_subset {X : Type*} {m : ℕ} (K : Set X) (U : Fin m → Set X) (i : Fin m) :
    orderedPiece K U i ⊆ K ∩ U i := fun _ hx => hx.1

theorem orderedPiece_measurable {X : Type*} [MeasurableSpace X] {m : ℕ}
    (K : Set X) (U : Fin m → Set X) (hK : MeasurableSet K)
    (hU : ∀ i, MeasurableSet (U i)) (i : Fin m) : MeasurableSet (orderedPiece K U i) := by
  apply (hK.inter (hU i)).diff
  apply MeasurableSet.iUnion
  intro j
  split_ifs
  · exact hU j
  · exact MeasurableSet.empty

theorem orderedPiece_disjoint {X : Type*} {m : ℕ} (K : Set X) (U : Fin m → Set X) :
    Pairwise (fun i j => Disjoint (orderedPiece K U i) (orderedPiece K U j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hxj.2 (mem_iUnion.mpr ⟨i,by simpa only [ite_eq_left h] using hxi.1.2⟩)
  · exact hxi.2 (mem_iUnion.mpr ⟨j,by simpa only [ite_eq_left h] using hxj.1.2⟩)

theorem orderedPiece_union {X : Type*} {m : ℕ} (K : Set X) (U : Fin m → Set X)
    (hc : K ⊆ ⋃ i, U i) : (⋃ i, orderedPiece K U i)=K := by
  classical
  apply Subset.antisymm
  · exact iUnion_subset fun i => (orderedPiece_subset K U i).trans inter_subset_left
  · intro x hx
    let s : Finset (Fin m) := Finset.univ.filter (fun i => x∈U i)
    have hs : s.Nonempty := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
      exact ⟨i,by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and];exact hi⟩
    let i := s.min' hs
    have him : i∈s := Finset.min'_mem s hs
    have hiU : x∈U i := (Finset.mem_filter.mp him).2
    refine mem_iUnion.mpr ⟨i,⟨⟨hx,hiU⟩,?_⟩⟩
    intro hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    by_cases hji : j < i
    · have hxj : x∈U j := by simpa only [ite_eq_left hji] using hj
      have hjm : j∈s := by simp only [s,Finset.mem_filter,Finset.mem_univ,true_and];exact hxj
      exact (not_lt_of_ge (Finset.min'_le s j hjm)) hji
    · simp only [ite_eq_right hji,notMem_empty] at hj

/-- A genuine finite precompact injective chart cover INSIDE the supplied
actual marking domain. The full covering preimage is not asserted compact. -/
theorem actual_compact_injective_charts (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set ℍ) (hU : IsOpen U) (K : Set (ActualPDE.Surface Γ)) (hK : IsCompact K)
    (hKU : K ⊆ OrbitSurface.projection Γ '' U) :
    ∃ (m : ℕ) (z : Fin m → ℍ) (r : Fin m → ℝ),
      (∀ i, 0<r i ∧ closedBall (z i) (r i) ⊆ U ∧
        InjOn (OrbitSurface.projection Γ) (closedBall (z i) (r i))) ∧
      K ⊆ ⋃ i, OrbitSurface.projection Γ '' ball (z i) (r i) := by
  classical
  have hlocal (x : K) : ∃ (z : ℍ) (r : ℝ), 0<r ∧ OrbitSurface.projection Γ z=x.val ∧
      closedBall z r ⊆ U ∧ InjOn (OrbitSurface.projection Γ) (closedBall z r) := by
    obtain ⟨z,hz,he⟩ := hKU x.property
    obtain ⟨a,ha,hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
    obtain ⟨b,hb,hbU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
    let r := min a b/2
    have hr : 0<r := half_pos (lt_min ha hb)
    have hra : r<a := (half_lt_self (lt_min ha hb)).trans_le (min_le_left _ _)
    have hrb : r<b := (half_lt_self (lt_min ha hb)).trans_le (min_le_right _ _)
    have hra' : closedBall z r ⊆ ball z a := fun w hw => (mem_closedBall.mp hw).trans_lt hra
    refine ⟨z,r,hr,he,?_,?_⟩
    · exact fun w hw => hbU ((mem_closedBall.mp hw).trans_lt hrb)
    · intro w hw y hy hwy
      exact congrArg Subtype.val (hi.injective (show (fun p : ball z a =>
        OrbitSurface.projection Γ p.val) ⟨w,hra' hw⟩ =
          (fun p : ball z a => OrbitSurface.projection Γ p.val) ⟨y,hra' hy⟩ from hwy))
  choose z r hr hz hsub hinj using hlocal
  have hcover : K ⊆ ⋃ x : K, OrbitSurface.projection Γ '' ball (z x) (r x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,⟨z ⟨x,hx⟩,mem_ball_self (hr _),hz _⟩⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover
    (fun x : K => OrbitSurface.projection Γ '' ball (z x) (r x))
    (fun x => (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_ball) hcover
  let e := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t,(fun i => z (e i).val),(fun i => r (e i).val),?_,?_⟩
  · intro i
    exact ⟨hr _,hsub _,hinj _⟩
  · intro x hx
    obtain ⟨a,hat,ha⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨a,hat⟩,?_⟩
    simpa only [Equiv.apply_symm_apply] using ha

/-- The literal source-quotient Borel piece of the chosen finite chart list. -/
def quotientPiece (Γ : Subgroup SL(2,ℝ)) {m : ℕ}
    (K : Set (ActualPDE.Surface Γ)) (z : Fin m → ℍ) (r : Fin m → ℝ) (i : Fin m) :
    Set (ActualPDE.Surface Γ) :=
  orderedPiece K (fun j => OrbitSurface.projection Γ '' ball (z j) (r j)) i

/-- Its actual measurable lift in that chart. -/
def liftedPiece (Γ : Subgroup SL(2,ℝ)) {m : ℕ}
    (K : Set (ActualPDE.Surface Γ)) (z : Fin m → ℍ) (r : Fin m → ℝ) (i : Fin m) : Set ℍ :=
  ball (z i) (r i) ∩ OrbitSurface.projection Γ ⁻¹' quotientPiece Γ K z r i

theorem projection_liftedPiece (Γ : Subgroup SL(2,ℝ)) {m : ℕ}
    (K : Set (ActualPDE.Surface Γ)) (z : Fin m → ℍ) (r : Fin m → ℝ) (i : Fin m) :
    OrbitSurface.projection Γ '' liftedPiece Γ K z r i=quotientPiece Γ K z r i := by
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    exact hw.2
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := (orderedPiece_subset K _ i hx).2
    exact ⟨w,⟨hw,hx⟩,rfl⟩

theorem measurable_liftedPiece (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] {m : ℕ}
    (K : Set (ActualPDE.Surface Γ)) (hK : MeasurableSet K)
    (z : Fin m → ℍ) (r : Fin m → ℝ) (i : Fin m) : MeasurableSet (liftedPiece Γ K z r i) := by
  apply isOpen_ball.measurableSet.inter
  apply OrbitSurface.measurable_projection Γ
  exact orderedPiece_measurable K _ hK
    (fun j => ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_ball).measurableSet) i

theorem liftedPiece_subset_closedBall (Γ : Subgroup SL(2,ℝ)) {m : ℕ}
    (K : Set (ActualPDE.Surface Γ)) (z : Fin m → ℍ) (r : Fin m → ℝ) (i : Fin m) :
    liftedPiece Γ K z r i ⊆ closedBall (z i) (r i) :=
  inter_subset_left.trans ball_subset_closedBall

theorem projected_liftedPieces_partition (Γ : Subgroup SL(2,ℝ)) {m : ℕ}
    (K : Set (ActualPDE.Surface Γ)) (z : Fin m → ℍ) (r : Fin m → ℝ)
    (hc : K ⊆ ⋃ i, OrbitSurface.projection Γ '' ball (z i) (r i)) :
    Pairwise (fun i j => Disjoint
      (OrbitSurface.projection Γ '' liftedPiece Γ K z r i)
      (OrbitSurface.projection Γ '' liftedPiece Γ K z r j)) ∧
      (⋃ i, OrbitSurface.projection Γ '' liftedPiece Γ K z r i)=K := by
  simp only [projection_liftedPiece,quotientPiece]
  exact ⟨orderedPiece_disjoint K _,orderedPiece_union K _ hc⟩

end WP.V5.Stage1.MovingArea
