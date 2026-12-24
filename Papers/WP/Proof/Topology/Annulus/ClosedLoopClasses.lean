import Papers.WP.Proof.External.ShortLoopStraighteningGeometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

noncomputable section
open Set
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Topology.SimpleLoopPrimitive

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def basedPath (f : ClosedLoop X) : Path (f.map 0) (f.map 0) where
  toContinuousMap := f.map
  source' := rfl
  target' := f.closed.symm

def basedClass (f : ClosedLoop X) : FundamentalGroup X (f.map 0) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (basedPath f))

def mapLoop (g : C(X,Y)) (f : ClosedLoop X) : ClosedLoop Y where
  map := g.comp f.map
  closed := congrArg g f.closed

lemma basedClass_map (g : C(X,Y)) (f : ClosedLoop X) :
    FundamentalGroup.map g (f.map 0) (basedClass f) = basedClass (mapLoop g f) := rfl

/-- Absence of proper positive powers in the actual based fundamental group. -/
def IsPrimitiveClass (f : ClosedLoop X) : Prop :=
  ∀ d : FundamentalGroup X (f.map 0), ∀ m : ℕ, 2 ≤ m → d^m ≠ basedClass f

lemma primitive_of_map (g : C(X,Y)) (f : ClosedLoop X)
    (h : IsPrimitiveClass (mapLoop g f)) : IsPrimitiveClass f := by
  intro d m hm he
  apply h (FundamentalGroup.map g (f.map 0) d) m hm
  erw [← map_pow,he,basedClass_map]

lemma mapLoop_eq_of_pointwise (f : ClosedLoop X) (g : C(X,Y)) (h : ClosedLoop Y)
    (he : ∀ t, g (f.map t) = h.map t) : mapLoop g f = h := by
  cases h
  cases f
  unfold mapLoop
  congr 1
  exact ContinuousMap.ext he

end WP.Topology.SimpleLoopPrimitive
