import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRealization

/-! The holomorphic arrows of the original integration atlas lift to Hodge frame changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale Realization

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R" => Joint.comparisons st

variable (e : Pieces.Arrow (R)) {u : Model d} (hu : u ∈ e.branch.change.source)

def sourcePatch (hu : u ∈ e.branch.change.source) : Patch u :=
  patch e.i (e.branch.source hu)

def image (v : Model d) : Point (families st e.j.1).base :=
  e.branch.point v ≫ (R e.i e.j).span.right ≫ (P e.j).j

theorem image_eq (hu : u ∈ e.branch.change.source) :
    ∀ᶠ v in 𝓝 u, image e v = base e.j (e.branch.change v) := by
  filter_upwards [e.branch.change.open_source.mem_nhds hu] with v hv
  rw [image,← Category.assoc,e.branch.right v hv]
  rfl

theorem image_regular (hu : u ∈ e.branch.change.source) : AnalyticPoints (image e) u :=
  (e.branch.regular u hu).comp _

def targetPatch (hu : u ∈ e.branch.change.source) : Patch u :=
  Patch.ofFamily e.j.1 (image_regular e hu)

theorem target_projects (hu : u ∈ e.branch.change.source) :
    ∀ᶠ v in 𝓝 u, (targetPatch e hu).param v ≫
      (Chart.patch e.j.1 (Patch.atBase e.j.1 (image e) u)).inc =
        base e.j (e.branch.change v) := by
  filter_upwards [Patch.ofFamily_projects e.j.1 (image_regular e hu), image_eq e hu]
    with v hv hw
  exact hv.trans hw

/-- View the given geometric family over the original comparison scheme in both big charts. -/
def ambient (hu : u ∈ e.branch.change.source) :
    Span (sourcePatch e hu) (targetPatch e hu) (R e.i e.j).W :=
  MarkedChartSpan.composeRight (P e.j).j
    (MarkedChartSpan.composeRight (P e.i).j (R e.i e.j).span.flip).flip

/-- Simultaneous refinement retains the original isomorphism as well as both parameter germs. -/
theorem realizes (hu : u ∈ e.branch.change.source) :
    let a := sourcePatch e hu
    let b := targetPatch e hu
    let C := ambient e hu
    ∃ (g : Arrow a b) (s : Model d → Point (restricted a b C)),
      AnalyticPoints s u ∧ ∀ᶠ v in 𝓝 u,
        s v ≫ forget a b C = e.branch.point v ∧ s v ≫ transport a b C = g.branch v := by
  let _ := (R e.i e.j).affine
  apply through (sourcePatch e hu) (targetPatch e hu) (ambient e hu) (e.branch.regular u hu)
  · filter_upwards [e.branch.change.open_source.mem_nhds hu, patch_projects e.i
      (e.branch.source hu)] with v hv hp
    change e.branch.point v ≫ (R e.i e.j).span.left ≫ (P e.i).j = _
    rw [← Category.assoc,e.branch.left v hv]
    exact hp.symm
  · exact (Patch.ofFamily_projects e.j.1 (image_regular e hu)).mono fun _ h => h.symm

def arrow (hu : u ∈ e.branch.change.source) : Arrow (sourcePatch e hu) (targetPatch e hu) :=
  (realizes e hu).choose

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
