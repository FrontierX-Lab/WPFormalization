import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic

noncomputable section
open MeasureTheory Set
namespace WP.Geometry.HyperbolicArea

/-- Local preservation of actual image measures extends to every Borel set
on which a continuous map is injective. The proof uses a countable disjoint
refinement of an open cover, not an assumed global preservation law. -/
theorem measure_image_of_locally_measure_image
    {α β:Type*} [TopologicalSpace α] [PolishSpace α] [Nonempty α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [T2Space β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (μ:Measure α) (ν:Measure β) (f:α→β) (hf:Continuous f)
    (hlocal:∀ x:α, ∃ U:Set α,IsOpen U ∧ x∈U ∧
      ∀ A⊆U,MeasurableSet A→ν (f '' A)=μ A)
    {s:Set α} (hs:MeasurableSet s) (hinj:Set.InjOn f s) : ν (f '' s)=μ s := by
  classical
  choose U hU hx harea using hlocal
  obtain ⟨c,hc⟩ := isLindelof_univ.indexed_countable_subcover U hU (by
    intro x _
    exact mem_iUnion.mpr ⟨x,hx x⟩)
  let D : ℕ→Set α := fun n => s∩disjointed (fun k => U (c k)) n
  have hDs (n:ℕ) : D n⊆s := inter_subset_left
  have hDU (n:ℕ) : D n⊆U (c n) :=
    inter_subset_right.trans (disjointed_subset _ _)
  have hm (n:ℕ) : MeasurableSet (D n) :=
    hs.inter (MeasurableSet.disjointed (fun k => (hU (c k)).measurableSet) n)
  have hdis : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    pairwise_disjoint_mono (disjoint_disjointed _) fun _ => inter_subset_right
  have hcover : (⋃n,D n)=s := by
    simp only [D,←inter_iUnion,iUnion_disjointed,univ_subset_iff.mp hc,inter_univ]
  have him (n:ℕ) : MeasurableSet (f '' D n) :=
    (hm n).image_of_continuousOn_injOn hf.continuousOn (hinj.mono (hDs n))
  have hidis : Pairwise (fun i j => Disjoint (f '' D i) (f '' D j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro y ⟨a,ha,he⟩ ⟨b,hb,hf'⟩
    have hab := hinj (hDs i ha) (hDs j hb) (he.trans hf'.symm)
    subst b
    exact Set.disjoint_left.mp (hdis hij) ha hb
  calc
    ν (f '' s)=ν (⋃n,f '' D n) := by rw [←image_iUnion,hcover]
    _ = ∑' n,ν (f '' D n) := measure_iUnion hidis him
    _ = ∑' n,μ (D n) := by
      congr 1
      funext n
      exact harea (c n) (D n) (hDU n) (hm n)
    _ = μ (⋃n,D n) := (measure_iUnion hdis hm).symm
    _ = μ s := by rw [hcover]

end WP.Geometry.HyperbolicArea
