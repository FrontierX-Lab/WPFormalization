import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingDirectedTree

/-! Compute weights of products of actual integer twists on the oriented chamber tree. -/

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

namespace Directed

variable {C} (D : C.Directed)

theorem fixes (i : Fin r) : (C.axis i).deck • D.left i = D.left i := by
  have hw : (C.axis i).deck ∈ wallStabilizer Γ C.axis (C.wall i) := by
    rw [wallStabilizer_eq_primitive_zpowers Γ C.axis (C.wall i) i 1 rfl]
    simpa only [one_mul,inv_one,mul_one] using Subgroup.mem_zpowers (C.axis i).deck
  exact wallStabilizer_fixes_chamber Γ C.axis C.simple (C.wall i) _ hw (D.left i)
    (D.edges i).2.1

def Weights (f : S.M.geometricAut) (m : Fin r → ℤ) : Prop :=
  ∃ q : C.Chamber → Deck Γ,
    (∀ v (d : Deck Γ), d • v = v → f.val d = q v * d * (q v)⁻¹) ∧
    ∀ i, (q (D.left i))⁻¹ * q (D.right i) = (C.axis i).deck ^ (m i)

theorem unit : D.Weights 1 0 := by
  exact ⟨fun _ => 1,fun _ _ _ => by simp,fun _ => by simp⟩

theorem single (i : Fin r) (m : ℤ) (f : S.M.geometricAut)
    (hf : NativeIntegralCuffWords (D := C.pants) (A.index i) m f.val) :
    D.Weights f (Pi.single i m) := by
  obtain ⟨v,hv,he⟩ := exists_original_physical_singleton_periods Γ C.axis C.simple
    (fun j => C.pants.sides (A.index j)) D.left D.right D.edges i f.val m hf.1
    (nativeIntegralCuffWords_right (A.index i) m f.val hf)
  refine ⟨v,hv,fun j => ?_⟩
  simpa only [Pi.single_apply] using he j

theorem mul {f g : S.M.geometricAut} {m n : Fin r → ℤ}
    (hf : D.Weights f m) (hg : D.Weights g n) : D.Weights (f * g) (m + n) := by
  obtain ⟨q,hq,h⟩ := hf
  obtain ⟨p,hp,h'⟩ := hg
  have hc := original_cut_inner_frames_compose_periods Γ C.axis f.val g.val q p hq hp
  exact ⟨_,hc.1,fun i => hc.2 _ _ _ _ _ (D.fixes i) (h i) (h' i)⟩

end Directed
end Rim
end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
