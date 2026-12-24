import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplayOverlap

/-! Restriction of a split determinant window to the region in which
a chosen family of compactly supported tests represents it. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

open FibreIntegral.Relative.Density

variable {g n d u v r s : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {k : DetFrames P}
    {i j : Index Y} {x y z w : Model d} {c e : ℂ}

def Meets (U : Resolved ((k i).read ((P i).coordinates.point z)) u v c)
    (V : Resolved ((k j).read ((P j).coordinates.point w)) r s e)
    (a : P.curve i z ⟶ P.curve j w) (A B : Display d) : Prop :=
  ∀ V' : Resolved ((k j).read ((P j).coordinates.point w)) u v e, HEq V' V →
    Normalized.Meeting U V' (asFamilyIso a) A B z w

theorem Meets.related {U : Resolved ((k i).read ((P i).coordinates.point z)) u v c}
    {V : Resolved ((k j).read ((P j).coordinates.point w)) r s e}
    {a : P.curve i z ⟶ P.curve j w} {A B : Display d} (h : Meets U V a A B) :
    Related (k := k) (i := i) (j := j) (x := z) (y := w) U.norm.data V.norm.data a
      (A.potential z) (B.potential w) := by
  obtain ⟨rfl,rfl⟩ := Split.counts U.norm.data V.norm.data (asFamilyIso a)
  intro b hb
  obtain rfl := eq_of_heq hb
  exact (h V HEq.rfl).overlap

structure LocalDisplay (W : NormalWindow k i) (x : Model d) where
  domain : Set (Model d)
  isOpen : IsOpen domain
  contains : x ∈ domain
  inside : domain ⊆ W.domain
  disk : Display d

variable {W : NormalWindow k i} {V : NormalWindow k j}

def LocalDisplay.restrict (A : LocalDisplay W x) : NormalWindow k i where
  domain := A.domain
  isOpen := A.isOpen
  inside _ h := W.inside (A.inside h)
  u := W.u
  v := W.v
  coeff := W.coeff
  analytic y hy := W.analytic y (A.inside hy)
  solution y hy := W.solution y (A.inside hy)

def LocalDisplay.compare (A : LocalDisplay W x) (B : LocalDisplay V y)
    (hz : z ∈ A.domain) (hw : w ∈ B.domain) (a : P.curve i z ⟶ P.curve j w) : Prop :=
  Meets (k := k) (i := i) (j := j) (z := z) (w := w) (W.solution z (A.inside hz))
    (V.solution w (B.inside hw)) a A.disk B.disk

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
