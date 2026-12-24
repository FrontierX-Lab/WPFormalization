import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricWindows
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormalizedAuxiliary

/-! Finite reduced zero schemes of the actual power sections are invariant
under a marked isomorphism. The argument uses the natural ideal sheaf,
including the scheme structure at a possible zero near a node. -/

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

namespace Evaluation

open Deligne.Split Deligne.Split.Vanishing ArbitraryLogarithmic

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {g n k l d u v : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {a : F ≅ G} {c w : ℂ} {P : Resolved x k l c} {Q : Resolved y k l w}

theorem pull_finite {X Y : Scheme.{0}} (I : X.IdealSheafData) (J : Y.IdealSheafData)
    (f : Y ⟶ X) [IsIso f] (h : I.comap f = J)
    (hI : Finite ↥I.subscheme ∧ IsReduced I.subscheme) :
    Finite ↥J.subscheme ∧ IsReduced J.subscheme := by
  obtain ⟨r,hr⟩ := zero_square h
  have : IsIso r := by
    rw [← hr.isoPullback_hom_fst]
    infer_instance
  obtain ⟨hf,hred⟩ := hI
  exact ⟨Finite.of_injective r r.isOpenEmbedding.injective, isReduced_of_isOpenImmersion r⟩

section

variable {K : Type} [Field K] [IsAlgClosed K]
    {A B : StableMarkedCurveFamily (pt K) g n} {D : Cut A d u}

theorem geometric_iff :
    GeometricOver (K := K) D ↔
      Finite ↥(ideal A (d := d) ⟨D.eqn, D.grade⟩).subscheme ∧
      IsReduced (ideal A (d := d) ⟨D.eqn, D.grade⟩).subscheme := by
  let s : actualStablePowerPiece A d := ⟨D.eqn, D.grade⟩
  constructor
  · rintro ⟨L,hL⟩
    exact finite_of_divisor A s L hL.symm
  · rintro ⟨hf,hr⟩
    exact ⟨divisor A s,(divisor_eqn A s).symm⟩

private theorem moved_eqn {R : Type} [CommRing R]
    {U V : StableMarkedCurveFamily (pt R) g n} (e : U ≅ V) (D : Cut U d u) :
    forward e D.eqn = (D.move e).eqn := by
  have he := (Cut.transport e D).equation
  rw [Units.val_one, one_smul] at he
  exact he

def SimpleZero {X : Scheme.{0}} (J : X.IdealSheafData) : Prop :=
  Finite ↥J.subscheme ∧ IsReduced J.subscheme

def FiniteCut {R : Type} [CommRing R] {U : StableMarkedCurveFamily (pt R) g n}
    (D : Cut U d u) : Prop := SimpleZero (ideal U (d := d) ⟨D.eqn,D.grade⟩)

theorem FiniteCut.move {R : Type} [CommRing R] {U V : StableMarkedCurveFamily (pt R) g n}
    {D : Cut U d u} (a : U ≅ V) (h : FiniteCut D) : FiniteCut (D.move a) := by
  let s : actualStablePowerPiece U d := ⟨D.eqn, D.grade⟩
  let t : actualStablePowerPiece V d := ⟨(D.move a).eqn, (D.move a).grade⟩
  have hi := ideal_forward (R := R) (H := V) U a s t (moved_eqn a D)
  exact pull_finite (ideal U s) (ideal V t) a.inv.iso.hom hi h

theorem GeometricOver.move (e : A ≅ B) (h : GeometricOver (K := K) D) :
    GeometricOver (K := K) (D.move e) := by
  have hf : FiniteCut D := (geometric_iff (D := D)).mp h
  exact (geometric_iff (D := D.move e)).mpr (hf.move e)

end

theorem Geometric.move {D : Cut F d u} (a : F ≅ G) (h : Geometric D) :
    Geometric (D.move a) := GeometricOver.move (K := ℂ) (D := D) a h

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
