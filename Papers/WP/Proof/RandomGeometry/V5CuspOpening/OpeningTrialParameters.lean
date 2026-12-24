import Papers.WP.Proof.Local.ActualCutFibres.ImageBorel

/-! The cutoff depends on the actual holonomy and its full-dimensional core.
Forgetting fixed or varying peripheral lengths retains exactly that holonomy. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Topology
open scoped UpperHalfPlane

namespace WP.V5.CuspOpening

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource

abbrev OpeningRepresentation (R : CofiniteSurfaceGroup) :=
  {ρ : Representation R // (interior (CoreCover.coreDomain ρ.hom.range)).Nonempty}

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

def openingRepresentationOfMarked (ρ : MarkedRepresentation P L) : OpeningRepresentation R :=
  ⟨ρ.val,ρ.property.core_interior_nonempty⟩

theorem continuous_opening_representation_of_marked :
    Continuous (openingRepresentationOfMarked (P:=P) (L:=L)) :=
  continuous_subtype_val.subtype_mk _

def openingRepresentationOfTotal {Z : Set (Fin n)}
    (ρ : TotalRepresentation P Z) : OpeningRepresentation R :=
  ⟨ρ.val.2,ρ.property.core_interior_nonempty⟩

theorem continuous_opening_representation_of_total {Z : Set (Fin n)} :
    Continuous (openingRepresentationOfTotal (P:=P) (Z:=Z)) :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk _

theorem continuous_opening_deck_evaluation (w : Deck R.val) :
    Continuous (fun ρ : OpeningRepresentation R => ρ.val.hom w) :=
  (WP.V5.ActualCutFibres.continuous_holonomy_eval w).comp continuous_subtype_val

end WP.V5.CuspOpening
