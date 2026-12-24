import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRadiusOverlap

/-! One may construct the displays independently at each centre.
The comparison criterion only tests pairs of admissible displays at
a common geometric fibre. In particular it allows unrelated covers
and unrelated radii even for two choices on one chart. -/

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

def Compares (U : Resolved ((k i).read ((P i).coordinates.point z)) u v c)
    (V : Resolved ((k j).read ((P j).coordinates.point w)) r s e)
    (a : P.curve i z ⟶ P.curve j w) (A B : Display d) : Prop :=
  ∀ V' : Resolved ((k j).read ((P j).coordinates.point w)) u v e, HEq V' V →
    Normalized.Meeting U V' (asFamilyIso a) A B z w ∨
    Normalized.Staged U V' (asFamilyIso a) A B z w

theorem Compares.related {U : Resolved ((k i).read ((P i).coordinates.point z)) u v c}
    {V : Resolved ((k j).read ((P j).coordinates.point w)) r s e}
    {a : P.curve i z ⟶ P.curve j w} {A B : Display d} (h : Compares U V a A B) :
    Related (k := k) (i := i) (j := j) (x := z) (y := w) U.norm.data V.norm.data a
      (A.potential z) (B.potential w) := by
  obtain ⟨rfl,rfl⟩ := Split.counts U.norm.data V.norm.data (asFamilyIso a)
  intro b hb
  obtain rfl := eq_of_heq hb
  exact (h V HEq.rfl).elim Normalized.Meeting.overlap Normalized.Staged.overlap

variable {W : NormalWindows k}

structure LocalChoice (W : NormalWindows k) where
  valid : ∀ i x hx, LocalDisplay (W.patch i x hx) x → Prop
  exists_valid : ∀ i x hx, ∃ A, valid i x hx A
  compare : ∀ i j x y hx hy A B, valid i x hx A → valid j y hy B →
    ∀ z w (hz : z ∈ A.domain) (hw : w ∈ B.domain) (a : P.curve i z ⟶ P.curve j w),
      Compares (k := k) (i := i) (j := j) (z := z) (w := w)
        (A.restrict.solution z hz) (B.restrict.solution w hw) a A.disk B.disk

namespace LocalChoice

variable (T : LocalChoice W)

def region (i x hx) := (T.exists_valid i x hx).choose

theorem valid_region (i x hx) : T.valid i x hx (T.region i x hx) :=
  (T.exists_valid i x hx).choose_spec

def small : NormalWindows k where
  patch i x hx := (T.region i x hx).restrict
  contains i x hx := (T.region i x hx).contains

def localized : Localized T.small.windows where
  value i x hx := (T.region i x hx).disk.potential
  smooth i x hx := (T.region i x hx).disk.smooth.contDiffOn
  compare i j x y hx hy z w hz hw a := Compares.related (T.compare i j x y hx hy _ _
    (T.valid_region i x hx) (T.valid_region j y hy) z w hz hw a)

end LocalChoice

def DisplayAtlas.choices (T : DisplayAtlas W) : LocalChoice W where
  valid i x hx A := T.region i x hx = A
  exists_valid i x hx := ⟨T.region i x hx,rfl⟩
  compare i j x y hx hy A B hA hB z w hz hw a V hV := by
    subst A B
    exact Or.inl (T.agree i j x y hx hy z w hz hw a V hV)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
