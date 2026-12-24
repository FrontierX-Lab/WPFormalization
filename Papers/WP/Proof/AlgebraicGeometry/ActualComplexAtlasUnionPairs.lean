import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAtlasUnion

/-! Comparison schemes and inclusions for the union of two real chart atlases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion

variable {g n d : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g n}
  {P : Pieces Y d} {Q : Pieces Z d}


variable (R : P.Pairs) (S : Q.Pairs) (h : StableMarkedFamilyOver.chartAtlas Y)
    (k : StableMarkedFamilyOver.chartAtlas Z) (hr : 2 < 2 * g + n)

open Pieces

def pairs : (charts P Q).Pairs := by
  rintro ⟨i | i,s⟩ ⟨j | j,t⟩
  · let a := R ⟨i,s⟩ ⟨j,t⟩
    exact ⟨a.W,a.affine,a.span,a.universal,a.finite,a.left,a.right⟩
  · exact ((charts P Q).exists_pair (atlas h k) hr _ _).some
  · exact ((charts P Q).exists_pair (atlas h k) hr _ _).some
  · let a := S ⟨i,s⟩ ⟨j,t⟩
    exact ⟨a.W,a.affine,a.span,a.universal,a.finite,a.left,a.right⟩

def first : OpenSmoothChartMap (realDiagram R) (realDiagram (pairs R S h k hr)) where
  onIndex := left Z
  onArrow a := ⟨left Z a.i, left Z a.j, a.x, a.y, a.w, a.hx, a.hy, a.left, a.right⟩
  onChart _ := id
  mapsChart _ _ hz := hz
  smooth _ := contDiffOn_id
  source_eq _ := rfl
  target_eq _ := rfl
  mapsOverlap _ _ hx := hx
  commutes _ _ _ := rfl

def second : OpenSmoothChartMap (realDiagram S) (realDiagram (pairs R S h k hr)) where
  onIndex := right Y
  onArrow a := ⟨right Y a.i, right Y a.j, a.x, a.y, a.w, a.hx, a.hy, a.left, a.right⟩
  onChart _ := id
  mapsChart _ _ hz := hz
  smooth _ := contDiffOn_id
  source_eq _ := rfl
  target_eq _ := rfl
  mapsOverlap _ _ hx := hx
  commutes _ _ _ := rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion
