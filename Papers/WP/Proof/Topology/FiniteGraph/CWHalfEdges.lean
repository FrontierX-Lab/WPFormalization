import Papers.WP.Proof.Topology.FiniteGraph.CWEdgeInterior
import Papers.WP.Proof.Topology.FiniteGraph.CWEdgeGenerators

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

lemma edgePath_injOn_Ioc (e : Edge (X := X)) : InjOn (edgePath e) (Ioc (0:unitInterval) 1) := by
  intro s hs t ht he
  by_cases hs1 : s = 1
  · subst s
    by_contra ht1
    have htp : t ∈ Ioo (0:unitInterval) 1 := ⟨ht.1,lt_of_le_of_ne ht.2 (Ne.symm ht1)⟩
    have heO : edgePath e t ∈ openCell 1 e := by
      rw [← edgePath_image_Ioo]
      exact mem_image_of_mem _ htp
    exact edgePath_one_not_mem_openCell e (he.symm ▸ heO)
  · by_cases ht1 : t = 1
    · subst t
      have hsp : s ∈ Ioo (0:unitInterval) 1 := ⟨hs.1,lt_of_le_of_ne hs.2 hs1⟩
      have heO : edgePath e s ∈ openCell 1 e := by
        rw [← edgePath_image_Ioo]
        exact mem_image_of_mem _ hsp
      exact (edgePath_one_not_mem_openCell e (he ▸ heO)).elim
    · exact edgePath_injOn_Ioo e ⟨hs.1,lt_of_le_of_ne hs.2 hs1⟩
        ⟨ht.1,lt_of_le_of_ne ht.2 ht1⟩ he

def midpoint : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

def armParameter (side : Bool) (t : unitInterval) : unitInterval :=
  if side then ⟨1-t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  else ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

lemma armParameter_injective (side : Bool) : Function.Injective (armParameter side) := by
  intro s t he
  apply Subtype.ext
  have he' := congrArg (fun u : unitInterval => u.val) he
  cases side <;> simp only [armParameter,Bool.false_eq_true,ite_false,ite_true] at he' <;> linarith

lemma armParameter_mem_left (t : unitInterval) : armParameter false t ∈ Ico (0:unitInterval) 1 := by
  change 0 ≤ t.val/2 ∧ t.val/2 < 1
  constructor <;> linarith [t.property.1,t.property.2]

lemma armParameter_mem_right (t : unitInterval) : armParameter true t ∈ Ioc (0:unitInterval) 1 := by
  change 0 < 1-t.val/2 ∧ 1-t.val/2 ≤ 1
  constructor <;> linarith [t.property.1,t.property.2]

lemma continuous_armParameter (side : Bool) : Continuous (armParameter side) := by
  cases side <;> unfold armParameter <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

@[simp] lemma armParameter_one (side : Bool) : armParameter side 1 = midpoint := by
  apply Subtype.ext
  cases side <;> norm_num [armParameter,midpoint]

/-- The two half edges are actual embedded compact arcs, even when the
original one-cell is a loop. Both are parametrized from a vertex to its midpoint. -/
def armMap (e : Edge (X := X)) (side : Bool) : C(unitInterval,X) :=
  ⟨fun t => edgePath e (armParameter side t), (edgePath e).continuous.comp (continuous_armParameter side)⟩

lemma armMap_injective (e : Edge (X := X)) (side : Bool) : Function.Injective (armMap e side) := by
  intro s t he
  apply armParameter_injective side
  cases side
  · exact edgePath_injOn_Ico e (armParameter_mem_left s) (armParameter_mem_left t) he
  · exact edgePath_injOn_Ioc e (armParameter_mem_right s) (armParameter_mem_right t) he

abbrev armImage (e : Edge (X := X)) (side : Bool) := Set.range (armMap e side)

def armHomeomorph (e : Edge (X := X)) (side : Bool) : unitInterval ≃ₜ armImage e side :=
  ((armMap e side).continuous.isClosedEmbedding (armMap_injective e side)).toIsEmbedding.toHomeomorph

lemma armImage_isCompact (e : Edge (X := X)) (side : Bool) : IsCompact (armImage e side) :=
  isCompact_range (armMap e side).continuous

def armVertex (e : Edge (X := X)) (side : Bool) : Vertex (X := X) :=
  if side then rightVertex e else leftVertex e

lemma armMap_zero (e : Edge (X := X)) (side : Bool) :
    armMap e side 0 = vertexPoint (armVertex e side) := by
  cases side
  · change edgePath e (armParameter false 0) = vertexPoint (leftVertex e)
    have hp : armParameter false 0 = 0 := by ext; norm_num [armParameter]
    rw [hp,(edgePath e).source,vertexPoint_left]
  · change edgePath e (armParameter true 0) = vertexPoint (rightVertex e)
    have hp : armParameter true 0 = 1 := by ext; norm_num [armParameter]
    rw [hp,(edgePath e).target,vertexPoint_right]

lemma armMap_one (e : Edge (X := X)) (side : Bool) : armMap e side 1 = edgePath e midpoint := by
  change edgePath e (armParameter side 1) = _
  rw [armParameter_one]

lemma armMap_mem_openCell_of_pos (e : Edge (X := X)) (side : Bool)
    (t : unitInterval) (ht : 0 < t) : armMap e side t ∈ openCell 1 e := by
  rw [← edgePath_image_Ioo]
  apply mem_image_of_mem
  cases side
  · change 0 < t.val/2 ∧ t.val/2 < 1
    have ht' : 0 < t.val := ht
    constructor <;> linarith [t.property.2]
  · change 0 < 1-t.val/2 ∧ 1-t.val/2 < 1
    have ht' : 0 < t.val := ht
    constructor <;> linarith [t.property.2]

end WP.Topology.FiniteGraphPI1
