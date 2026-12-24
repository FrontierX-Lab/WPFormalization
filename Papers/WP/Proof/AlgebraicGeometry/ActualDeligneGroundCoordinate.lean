import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneInclusionCoefficientMap

/-! Read the actual graded map on any subopen in both chosen charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.AlgebraicGeometry.CurveGenus

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι κ : Type}
    (O : ι → X.Opens) (F : Frames M O) (P : κ → X.Opens)
    (G : Frames N P) (a : M ⟶ N) (hO : iSup O = ⊤) (hP : iSup P = ⊤)

local notation "W" => joint O P
local notation "L" => jointLeft O F P
local notation "J" => jointRight O P G
local notation "hc" => joint_cover O P hO hP

def AtChart {ι κ : Type} {O : ι → X.Opens} {P : κ → X.Opens}
    {u : ∀ i j, Γ(X, O i ⊓ O j)} {v : ∀ i j, Γ(X, P i ⊓ P j)}
    (A : Graded O P u v) {Y : CommRingCat.{0}}
    (f : actualZariskiLineSectionRing O u →+* Y) (g : actualZariskiLineSectionRing P v →+* Y)
    (c : Y) : Prop :=
  ∀ d x, x ∈ actualZariskiLineSectionRing_grade O u d → g (A.hom x) = c ^ d * f x

theorem chain {ν : Type} {T : ν → X.Opens} {Y : CommRingCat.{0}}
    {u : ∀ i j, Γ(X, O i ⊓ O j)} {v : ∀ i j, Γ(X, P i ⊓ P j)}
    {w : ∀ i j, Γ(X, T i ⊓ T j)} {A : Graded O P u v} {B : Graded P T v w}
    {f : actualZariskiLineSectionRing O u →+* Y} {g : actualZariskiLineSectionRing P v →+* Y}
    {l : actualZariskiLineSectionRing T w →+* Y} {c r : Y} (ha : AtChart A f g c)
    (hb : AtChart B g l r) : AtChart (A.trans B) f l (r * c) := by
  intro d x hx
  change l (B.hom (A.hom x)) = _
  rw [hb d _ (A.grade d x hx), ha d x hx, mul_pow, mul_assoc]

private theorem chartIso (H : Frames M P) {i : ι} {j : κ} {V : X.Opens}
    (hi : V ≤ O i) (hj : V ≤ P j)
    (hf : ∀ s : Γ(M,V), actualOpenFrameSections (F i) hi s = actualOpenFrameSections (H j) hj s) :
    AtChart (viaIso O F P H hO hP (Iso.refl M)) (coord O F hi) (coord P H hj) 1 := by
  intro d x _
  rw [one_pow, one_mul]
  exact (coord_iso O F P H hO hP hi hj hf x).symm

private theorem chartFrames (H : Frames N O) {i : ι} {V : X.Opens} (hi : V ≤ O i) :
    AtChart (viaFrames O F a H) (coord O F hi) (coord O H hi)
      (openCoefficientRestriction hi (value O F H a i)) :=
  frame_coord O F H a hi

theorem graded_chart {i : ι} {j : κ} {V : X.Opens} (hi : V ≤ O i) (hj : V ≤ P j) :
    AtChart (gradedMap O F P G a hO hP) (coord O F hi) (coord P G hj)
      (openCoefficientRestriction (le_inf hi hj) (value W L J a (i,j))) := by
  let k : V ≤ W (i,j) := le_inf hi hj
  have hA := chartIso O F W hO hc L hi k (fun _ => rfl)
  have hB := chartFrames W L a J k
  have hC := chartIso W J P hc hP G k hj (fun _ => rfl)
  have ht := chain O W hA (chain W W hB hC)
  rw [one_mul, mul_one] at ht
  exact ht

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

def groundCoord {i : ι} {V : X.Opens} (hi : V ≤ O i) :
    actualAffineSectionRing p O (change O F) →+* Γ(X,V) :=
  coord O F hi

theorem ground_coord {i : ι} {j : κ} {V : X.Opens} (hi : V ≤ O i) (hj : V ≤ P j)
    (d : ℕ) (x : actualAffineSectionRing p O (change O F))
    (hx : x ∈ actualAffineSectionRing_grade p O (change O F) d) :
    groundCoord P G p hj (groundMap O F P G a hO hP p x) =
      openCoefficientRestriction (le_inf hi hj) (value W L J a (i,j)) ^ d *
        groundCoord O F p hi x :=
  graded_chart O F P G a hO hP hi hj d x hx

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
