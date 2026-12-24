import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterAffine

/-! The residue point is the complex limit of the representing points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {R S : Type} [CommRing R] [CommRing S] {W X : Scheme.{0}}

variable {I : Type} (l : Ultrafilter I) (p : W ⟶ pt ℂ)

local notation "V" => (finite l : Type)
local notation "F" => FieldOf l


def inclusion : pt F ⟶ pt V :=
  Spec.map (CommRingCat.ofHom (finite l).subtype)

def residue : pt ℂ ⟶ pt V :=
  Spec.map (CommRingCat.ofHom (standard l))

theorem inclusion_ground :
    inclusion l ≫ Spec.algebraMap ℂ V = Spec.algebraMap ℂ F := by
  rw [inclusion, Spec.algebraMap, ← Spec.map_comp]
  rfl

theorem residue_ground : residue l ≫ Spec.algebraMap ℂ V = 𝟙 _ := by
  rw [residue, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have e : (standard l).comp (algebraMap ℂ V) = RingHom.id ℂ :=
    RingHom.ext (standard_const l)
  rw [e, CommRingCat.ofHom_id, Spec.map_id]

def special (y : pt V ⟶ W) (hy : y ≫ p = Spec.algebraMap ℂ V) : Rational p :=
  ⟨residue l ≫ y, by rw [Category.assoc, hy, residue_ground]⟩

theorem specializes (y : pt V ⟶ W) (hy : y ≫ p = Spec.algebraMap ℂ V)
    (b : I → Rational p) (e : sample l (fun i => (b i).val) = read (inclusion l ≫ y)) :
    PointLimit (fun i => (b i).val) (l : Filter I) (special l p y hy).val := by
  intro r
  change Tendsto _ _ (𝓝 (read (residue l ≫ y) r))
  rw [residue, read_map, RingHom.comp_apply]
  apply near_coe.mp
  change Near l (sample l (fun i => (b i).val) r) _
  rw [e, inclusion, read_map]
  exact near_standard l (read y r)


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
