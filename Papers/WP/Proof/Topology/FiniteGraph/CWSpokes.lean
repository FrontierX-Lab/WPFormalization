import Papers.WP.Proof.Topology.FiniteGraph.CWStarContraction
import Mathlib.Topology.Subpath

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

def scale (t s : unitInterval) : unitInterval :=
  ⟨t.val*s.val, mul_nonneg t.property.1 s.property.1,
    (mul_le_mul_of_nonneg_left s.property.2 t.property.1).trans (by simpa using t.property.2)⟩

@[simp] lemma scale_zero (t : unitInterval) : scale t 0 = 0 := by ext; simp [scale]
@[simp] lemma scale_one (t : unitInterval) : scale t 1 = t := by ext; simp [scale]
lemma scale_le_left (t s : unitInterval) : scale t s ≤ t := by
  change t.val*s.val ≤ t.val
  nlinarith [s.property.2,t.property.1]
@[fun_prop] lemma continuous_scale : Continuous (fun p : unitInterval × unitInterval => scale p.1 p.2) := by
  unfold scale
  fun_prop

/-- The initial segment of an actual embedded half edge. -/
def armPrefix (e : Edge (X := X)) (side : Bool) (t : unitInterval) :
    Path (vertexPoint (armVertex e side)) (armMap e side t) where
  toFun s := armMap e side (scale t s)
  continuous_toFun := by fun_prop
  source' := by simp [armMap_zero]
  target' := by simp

lemma armPrefix_range_subset_star (a : Arm (X := X)) (t : unitInterval) (ht : t < 1) :
    range (armPrefix a.1 a.2 t) ⊆ vertexStar (armVertex a.1 a.2) := by
  rintro y ⟨s,rfl⟩
  exact (armMap_mem_own_star_iff a _).mpr ((scale_le_left t s).trans_lt ht)

lemma armPrefix_eq_subpath (e : Edge (X := X)) (side : Bool) (t : unitInterval) :
    armPrefix e side t = ((edgePath e).subpath (armParameter side 0) (armParameter side t)).cast
      (armMap_zero e side).symm rfl := by
  ext s
  change edgePath e (armParameter side (scale t s)) =
    edgePath e (Icc.convexComb (armParameter side 0) (armParameter side t) s)
  congr 1
  apply Subtype.ext
  cases side <;> simp [armParameter,scale,Icc.coe_convexComb] <;> ring

/-- A choice of an actual geometric route to a point, from a vertex either
constantly or along one embedded half edge. Existence is proved from CW coverage. -/
inductive PointRoute (y : X)
  | vertex (v : Vertex (X := X)) (eq : vertexPoint v = y)
  | arm (e : Edge (X := X)) (side : Bool) (t : unitInterval) (eq : armMap e side t = y)

lemma pointRoute_nonempty (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (y : X) :
    Nonempty (PointRoute y) := by
  rcases exists_vertex_or_halfEdge hhigh y with ⟨v,hv⟩ | ⟨e,b,t,ht⟩
  · exact ⟨.vertex v hv⟩
  · exact ⟨.arm e b t ht⟩

def PointRoute.vertexOf {y : X} : PointRoute y → Vertex (X := X)
  | .vertex v _ => v
  | .arm e b _ _ => armVertex e b

def PointRoute.leg {y : X} (r : PointRoute y) : Path (vertexPoint r.vertexOf) y :=
  match r with
  | .vertex v hv => (Path.refl (vertexPoint v)).cast rfl hv.symm
  | .arm e b t ht => (armPrefix e b t).cast rfl ht.symm

lemma PointRoute.vertexOf_eq_of_mem_star {y : X} (r : PointRoute y)
    (v : Vertex (X := X)) (hy : y ∈ vertexStar v) : r.vertexOf = v := by
  cases r with
  | vertex w hw =>
    change w = v
    exact (vertexPoint_mem_star_iff v w).mp (hw ▸ hy)
  | arm e b t ht =>
    change armVertex e b = v
    by_contra hne
    have hn : y ∈ nonincidentArms v := by
      apply mem_iUnion.mpr
      exact ⟨⟨(e,b),hne⟩,⟨t,ht⟩⟩
    exact hy (Or.inr hn)

lemma PointRoute.leg_range_subset_star {y : X} (r : PointRoute y)
    (v : Vertex (X := X)) (hy : y ∈ vertexStar v) : range r.leg ⊆ vertexStar v := by
  cases r with
  | vertex w hw =>
    rintro z ⟨s,rfl⟩
    change vertexPoint w ∈ vertexStar v
    exact hw ▸ hy
  | arm e b t ht =>
    have hv := (PointRoute.arm e b t ht).vertexOf_eq_of_mem_star v hy
    change armVertex e b = v at hv
    have ht' : t < 1 := by
      apply (armMap_mem_own_star_iff (e,b) t).mp
      simpa only [hv,ht] using hy
    have hr := armPrefix_range_subset_star (e,b) t ht'
    change range (armPrefix e b t) ⊆ vertexStar v
    simpa only [hv] using hr

variable [PreconnectedSpace X]

def PointRoute.spoke {x y : X} (r : PointRoute y) : Path x y :=
  (vertexPath x r.vertexOf).trans r.leg

def chosenRoute (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (y : X) :
    PointRoute y := Classical.choice (pointRoute_nonempty hhigh y)

def geometricSpokes (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (x y : X) :
    Path x y := (chosenRoute hhigh y).spoke

end WP.Topology.FiniteGraphPI1
