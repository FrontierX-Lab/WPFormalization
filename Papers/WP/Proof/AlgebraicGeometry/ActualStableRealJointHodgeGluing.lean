import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNewton
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeArrows

/-! Transitions on the actual affine isomorphism schemes of the unmarked genus-four atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u

open WP.Geometry.Prestable StableReal

local notation "st" => Newton.stable

variable {S : Scheme.{0}}

structure Neighbourhood (F : StableMarkedCurveFamily S 4 0) (x : S) where
  ring : CommRingCat.{0}
  inc : Spec ring ⟶ S
  op : IsOpenImmersion inc
  covered : x ∈ Set.range inc
  frame : Primal 4 (cartesianStableFamily F inc).prestable.projection

def neighbourhoodOf (b : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth b]
    (F : StableMarkedCurveFamily S 4 0) (x : S) : Neighbourhood F x :=
  Classical.choice (by
    obtain ⟨A,v,ho,hx,s,_⟩ := local_frames b F st x
    exact ⟨⟨A,v,ho,hx,s⟩⟩)

def EtaleComparison.whole {A B : CommRingCat.{0}}
    {q : Spec A ⟶ Spec (CommRingCat.of ℂ)} {p : Spec B ⟶ Spec (CommRingCat.of ℂ)}
    {G : StableMarkedCurveFamily (Spec A) 4 0} {F : StableMarkedCurveFamily (Spec B) 4 0}
    (D : EtaleComparison q p G F) : AffineComparison q p G F Γ(D.W, ⊤) := by
  let _ := D.isAffine st
  exact D.affine D.W.isoSpec.inv

namespace Chart

variable {i j : Charts st} (x : (families st i).base) (y : (families st j).base)

def patch (i : Charts st) (x : (families st i).base) :
    Neighbourhood (families st i).family x := by
  let _ : Smooth (families st i).ground :=
    SmoothOfRelativeDimension.smooth (WP.dimension 4 0) _
  exact neighbourhoodOf (families st i).ground (families st i).family x

theorem covered : x ∈ Set.range (patch i x).inc := (patch i x).covered

instance inc_open : IsOpenImmersion (patch i x).inc := (patch i x).op

def comparison (i j : Charts st) (x : (families st i).base) (y : (families st j).base) :=
  (overlap st i j (patch i x).inc (patch j y).inc).whole

abbrev A (i j : Charts st) (x : (families st i).base) (y : (families st j).base) :=
  Γ((overlap st i j (patch i x).inc (patch j y).inc).W, ⊤)

/-- Coordinates of the actual dual frames on the entire affine comparison. -/
def matrix (i j : Charts st) (x : (families st i).base) (y : (families st j).base) :
    Matrix (Fin 4) (Fin 4) (A i j x y) :=
  (comparison i j x y).compare (patch i x).frame (patch j y).frame

abbrev left := (comparison i j x y).fromLeft (patch i x).frame
abbrev right := (comparison i j x y).fromRight (patch j y).frame

theorem inverse :
    matrix i j x y * (right x y).matrix (left x y) = 1 ∧
      (right x y).matrix (left x y) * matrix i j x y = 1 :=
  (comparison i j x y).inverse (patch i x).frame (patch j y).frame

theorem triple (c : Leg (comparison i j x y).projection) :
    matrix i j x y * (right x y).matrix c = (left x y).matrix c :=
  (comparison i j x y).triple (patch i x).frame (patch j y).frame c

theorem refine_triple {M : Type} [CommRing M] [Algebra (A i j x y) M]
    [Module.Flat (A i j x y) M] {Z : Scheme.{0}}
    {r : Z ⟶ Spec (CommRingCat.of M)} {f : Z ⟶ (comparison i j x y).span.curve}
    (H : IsPullback f r (comparison i j x y).projection
      (Spec.algebraMap (A i j x y) M)) (c : Leg r) :
    (matrix i j x y).map (algebraMap (A i j x y) M) *
        ((right x y).restrict H).matrix c = ((left x y).restrict H).matrix c :=
  (comparison i j x y).refine_triple (patch i x).frame (patch j y).frame H c

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Hodge
