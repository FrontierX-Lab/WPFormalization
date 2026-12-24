import Papers.WP.Proof.Local.BorderedSource.MarkedBoundaryDescent
import Papers.WP.Proof.Local.BorderedSource.MarkedBorderedSurface

/-! A physical family for the original fixed-length slices, including faces
where some or all of the labelled ends are cusps. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local.Joint WP.V5.Local.WPSource

universe v

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
    {H : HyperbolicCurveGeometry.{0, v, 0} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)

/-- Realize the actual WP points and all their labelled markings simultaneously. -/
theorem exists_native_bordered_family :
    ∃ M : HuangBorderedModuliFamily.{0, v, 0} G, Nonempty (NativeBorderedFamilySource D M) := by
  apply exists_native_family_of_marked_boundaries
  intro h a k hs x hx ρ
  exact exists_marked_bordered_surface (W.typeData h (a + k) hs) x hx ρ

/-- Bordered models on the same WP moduli points. -/
def markedBoundaryFamily : HuangBorderedModuliFamily.{0, v, 0} G :=
  (exists_native_bordered_family D).choose

/-- The selected cores keep the supplied slices and the original peripheral labels. -/
def markedBoundarySource : ClassicalBorderedWPSource W (markedBoundaryFamily D) :=
  ⟨D, (exists_native_bordered_family D).choose_spec.some⟩

end WP.V5.Local.BorderedSource
