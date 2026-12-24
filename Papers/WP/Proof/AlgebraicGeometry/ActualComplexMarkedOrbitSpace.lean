import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedCountableCutoffs

/-! The orbit space of the actual marked complex curves, with the quotient topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable (P)

abbrev Objects := Σ i : Index Y, ↥(P i).coordinates.domain

abbrev objectCurve (x : P.Objects) := P.curve x.1 x.2.val

def orbitSetoid : Setoid P.Objects where
  r x y := Nonempty (P.objectCurve x ⟶ P.objectCurve y)
  iseqv := ⟨fun _ => ⟨𝟙 _⟩, fun {_ _} ⟨a⟩ => ⟨inv a⟩, fun {_ _ _} ⟨a⟩ ⟨b⟩ => ⟨a ≫ b⟩⟩

abbrev Orbits := Quotient P.orbitSetoid

def orbit : P.Objects → P.Orbits := Quotient.mk _

theorem orbit_eq (x y : P.Objects) :
    P.orbit x = P.orbit y ↔ Nonempty (P.objectCurve x ⟶ P.objectCurve y) :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ P.orbitSetoid x y h⟩

theorem orbit_continuous : Continuous P.orbit := continuous_quot_mk

theorem orbit_surjective : Function.Surjective P.orbit := Quotient.mk_surjective

def ofAffine (i : ι) (s : Rational (Y i).ground) : P.Orbits :=
  let j : Index Y := ⟨i,s⟩
  P.orbit ⟨j,(P j).x,(P j).mem⟩

def atCenter (i : ι) (s : Rational (Y i).ground) :
    let j : Index Y := ⟨i,s⟩
    P.curve j (P j).x ⟶ cartesianStableFamily (Y i).family s.val := by
  let j : Index Y := ⟨i,s⟩
  let v := (P j).coordinates.point (P j).x
  exact ((cartesianStableFamilyComposition (P j).j v).app (Y i).family).hom ≫
    eqToHom (congrArg (cartesianStableFamily (Y i).family) (P j).center)

theorem ofAffine_eq (i : ι) (s : Rational (Y i).ground) (x : P.Objects) :
    P.ofAffine i s = P.orbit x ↔
      Nonempty (cartesianStableFamily (Y i).family s.val ⟶ P.objectCurve x) := by
  rw [ofAffine, orbit_eq]
  exact ⟨fun ⟨a⟩ => ⟨inv (P.atCenter i s) ≫ a⟩,fun ⟨a⟩ => ⟨P.atCenter i s ≫ a⟩⟩

theorem ofAffine_surjective (x : P.Orbits) : ∃ i s, P.ofAffine i s = x := by
  obtain ⟨⟨j,y⟩,rfl⟩ := P.orbit_surjective x
  let v := (P j).coordinates.point y
  have hv : (v ≫ (P j).j) ≫ (Y j.1).ground = 𝟙 _ := by
    rw [Category.assoc]
    exact (P j).coordinates.ground_eq y.property
  exact ⟨j.1,⟨_,hv⟩,(P.ofAffine_eq _ _ _).mpr
    ⟨((cartesianStableFamilyComposition (P j).j v).app (Y j.1).family).inv⟩⟩

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
