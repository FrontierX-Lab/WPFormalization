import Papers.WP.Proof.AlgebraicGeometry.ActualCountableStableAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexStableMarkedPsi
import Papers.WP.Proof.AlgebraicGeometry.ActualStableKnownDimensionPresentation

/-! Real cotangent psi classes from the dimension theorem alone. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.AtlasDimension

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology

theorem Expected.with_connections (h : Expected g n) (hr : 2 < 2 * g + n) :
    ∃ P : Presentation g n, Nonempty P.Connections := by
  obtain ⟨ι, Y, hc, hf, hs, ht⟩ := PencilSlice.countable_atlas hr
  have ha : chartAtlas Y := fun X => ht X.ground X.family
  have hd (i : ι) : SmoothOfRelativeDimension (WP.dimension g n) (Y i).ground :=
    h.chart hr ha i
  exact ⟨ComplexEtale.presentation ha hr, presentation_connections ha hr⟩

variable (h : Expected g n) (hr : 2 < 2 * g + n)

def Expected.marked (h : Expected g n) (hr : 2 < 2 * g + n) : Presentation g n :=
  (h.with_connections hr).choose

def Expected.psi : Fin n → (h.marked hr).C.evenClass 1 :=
  (h.marked hr).psi (h.with_connections hr).choose_spec.some

theorem Expected.psi_eq (T : ∀ k, (h.marked hr).X.Frames k)
    (D : ∀ k, OpenComplexLineConnection (h.marked hr).C
      ((h.marked hr).X.line k (T k))) :
    h.psi hr = (h.marked hr).X.realPsi T D :=
  (h.marked hr).psi_independent (h.with_connections hr).choose_spec.some T D

def trinion_psi : Fin 3 → (Expected.trinion.marked (by decide)).C.evenClass 1 :=
  Expected.trinion.psi (by decide)

def elliptic_psi : Fin 1 → (Expected.elliptic.marked (by decide)).C.evenClass 1 :=
  Expected.elliptic.psi (by decide)

def four_psi : Fin 4 → (Expected.four.marked (by decide)).C.evenClass 1 :=
  Expected.four.psi (by decide)

end WP.AlgebraicGeometry.MarkedCurves.AtlasDimension
