import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingGeneratedWeights

/-! Derive the exact kernel from the geometric criterion of being inner in each chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}


namespace Adapted

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E}
local notation "H" => MulAction.stabilizer S.G w
variable (A : Adapted S V w pr)

open WP.V5.Local.CutTree WP.V5.Local.BorderedSource

namespace Rim

variable {A} (C : A.Rim)

local notation "π" => mappingClassOf S.P S.M
local notation "Γ" => S.Source.val

variable {G : Type*} [Group G]

def Intrinsic (φ : H →* G) : Prop :=
  ∀ (u : H) (f : S.M.geometricAut), π f = u.val → (φ u = 1 ↔ C.Chamberwise f)

theorem exactness (φ : H →* G) (h : C.Intrinsic φ) (i₀ : Fin r) (hn : C.Noncyclic) :
    φ.ker = Subgroup.closure C.generators := by
  obtain ⟨D⟩ := C.directed
  apply le_antisymm
  · intro u hu
    let _ := S.M.inner_normal
    obtain ⟨f,hf⟩ : ∃ f, π f = u.val⁻¹ := QuotientGroup.mk'_surjective S.M.inner _
    have he : φ u⁻¹ = 1 := by
      change φ u = 1 at hu
      rw [map_inv,hu,inv_one]
    exact D.generates i₀ hn f (by rw [map_inv,hf,inv_inv]) ((h u⁻¹ f hf).mp he)
  rw [Subgroup.closure_le]
  rintro u ⟨j,m,f,hf,he⟩
  obtain ⟨q,hq,_⟩ := D.single j m f hf
  have hi : π f = u.val⁻¹ := by rw [← he,map_inv,inv_inv]
  have ht := (h u⁻¹ f hi).mpr (fun v => ⟨q v,hq v⟩)
  change φ u = 1
  rw [map_inv,inv_eq_one] at ht
  exact ht

end Rim
end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
