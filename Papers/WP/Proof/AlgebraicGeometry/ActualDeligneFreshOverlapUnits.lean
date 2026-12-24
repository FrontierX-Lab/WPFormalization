import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshJetOverlap

/-! A common affine overlap and its two evaluated units for all powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

open WP.AlgebraicGeometry.CurveGenus
open ArbitraryLogarithmic Coefficients

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

local notation "O" => coverOf (old F h)
local notation "P" => coverOf F
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C (old F h))
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "ι" => inclusionLine F h

namespace Chart

variable {F h} (c : Chart F h)

variable (e : Chart F h)

local notation "res" => openCoefficientRestriction

structure Common where
  W : F.prestable.curve.affineOpens
  left : W ≤ c.U
  right : W ≤ e.U
  contained : last F ⁻¹ᵁ W.val = ⊤
  u : Γ(F.prestable.curve,W.val)ˣ
  equation : res (show W.val ≤ c.U.val from left) c.t =
    res (show W.val ≤ e.U.val from right) e.t * u

theorem common : Nonempty (c.Common e) := by
  let q := F.prestable.projection
  let : IsProper q := F.prestable.proper
  let : F.prestable.curve.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let W : F.prestable.curve.affineOpens :=
    ⟨c.U.val ⊓ e.U.val, c.U.property.inf e.U.property⟩
  have hl : W ≤ c.U := inf_le_left (a := c.U.val) (b := e.U.val)
  have hr : W ≤ e.U := inf_le_right (a := c.U.val) (b := e.U.val)
  have hs : last F ⁻¹ᵁ W.val = ⊤ := by
    apply top_unique
    intro x _
    exact ⟨show x ∈ last F ⁻¹ᵁ c.U.val by rw [c.contains]; trivial,
      show x ∈ last F ⁻¹ᵁ e.U.val by rw [e.contains]; trivial⟩
  obtain ⟨u, hu⟩ := c.associate_of_le (e.shrink hr hs) hl
  exact ⟨⟨W,hl,hr,hs,u,hu⟩⟩

namespace Common

variable {c e} (m : c.Common e)

def target := e.shrink m.right m.contained

def p : Rˣ := Units.map (m.target.evaluation.toMonoidHom) m.u

def q : Rˣ := Units.map (m.target.evaluation.toMonoidHom) (c.frameChange m.target m.left)

theorem zero : m.target.evaluation m.target.t = 0 := by
  let := m.target.algebra
  change m.target.t ∈ RingHom.ker m.target.evaluation.toRingHom
  rw [m.target.kernel]
  exact Ideal.subset_span rfl

end Common

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
