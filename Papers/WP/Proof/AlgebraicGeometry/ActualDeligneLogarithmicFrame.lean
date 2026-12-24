import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneOpenLogarithmicPairing
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNaturalPowerTransport

/-! Pullback compatible frames on arbitrary stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}


variable {F G H : StableMarkedCurveFamily S g n}

variable {V : Scheme.{0}} {U : StableMarkedCurveFamily W g n} {s : ℕ}

theorem PowerFrame.basis_transport (x : PowerFrame F d r)
    (p : Spec (CommRingCat.of R) ⟶ S)
    (u : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) (i : Fin r) :
    forward (direct F p u) ((x.basis (u ≫ p)).val i) =
      pull (cartesianStableFamily F p) u ((x.basis p).val i) := by
  rw [basis_val, basis_val, x.natural]

theorem PowerFrame.overlap (x : PowerFrame F d r) (y : PowerFrame U d s)
    (p : Spec (CommRingCat.of R) ⟶ S)
    (q : Spec (CommRingCat.of R) ⟶ W)
    (a : cartesianStableFamily F p ≅ cartesianStableFamily U q)
    (u : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (b : cartesianStableFamily F (u ≫ p) ≅ cartesianStableFamily U (u ≫ q))
    (he : b ≪≫ direct U q u = direct F p u ≪≫ changedIso a u) :
    Units.map (Spec.preimage u).hom.toMonoidHom ((x.basis p).unit (y.basis q) a) =
      (x.basis (u ≫ p)).unit (y.basis (u ≫ q)) b :=
  SectionBasis.unit_square _ _ a u _ _ b (direct F p u) (direct U q u)
    (x.basis_transport p u) (y.basis_transport q u) he

structure TripleFrame (F : StableMarkedCurveFamily S g n) where
  dim₂ : ℕ
  dim₃ : ℕ
  dim₄ : ℕ
  two : PowerFrame F 2 dim₂
  three : PowerFrame F 3 dim₃
  four : PowerFrame F 4 dim₄

namespace TripleFrame

variable (x : TripleFrame F) (y : TripleFrame U)

def read (p : Spec (CommRingCat.of R) ⟶ S) : Triple (cartesianStableFamily F p) :=
  ⟨_,_,_,x.two.basis p,x.three.basis p,x.four.basis p⟩

theorem overlap
    (p : Spec (CommRingCat.of R) ⟶ S)
    (q : Spec (CommRingCat.of R) ⟶ W)
    (a : cartesianStableFamily F p ≅ cartesianStableFamily U q)
    (u : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (b : cartesianStableFamily F (u ≫ p) ≅ cartesianStableFamily U (u ≫ q))
    (he : b ≪≫ direct U q u = direct F p u ≪≫ changedIso a u) :
    Units.map (Spec.preimage u).hom.toMonoidHom
      ((x.read p).transition (y.read q) a) =
        (x.read (u ≫ p)).transition (y.read (u ≫ q)) b := by
  simp only [read, Triple.transition, map_mul, map_pow, map_inv]
  rw [PowerFrame.overlap _ _ p q a u b he,
    PowerFrame.overlap _ _ p q a u b he,
    PowerFrame.overlap _ _ p q a u b he]

end TripleFrame

end WP.AlgebraicGeometry.MarkedCurves.Deligne
