import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshAdaptedBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCartierOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetChartChange

/-! The two actual factors of a jet on a smaller Cartier chart. -/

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

variable (e : Chart F h) (l : e.U ≤ c.U) {r d : ℕ}
    {x : SectionBasis (old F h) d r} (z : c.Extension x)

local notation "res" => openCoefficientRestriction
abbrev coefficientRing := Γ(F.prestable.curve, e.U.val)
local notation "D" => coefficientRing e

def frameChange : Dˣ :=
  Coefficients.transition P B e.hj ((show e.U.val ≤ c.U.val from l).trans c.hj)

theorem shifted (u : Dˣ) (hu : res (show e.U.val ≤ c.U.val from l) c.t = e.t * u)
    (j : Fin d) :
    letI := e.algebra
    e.readJet d (z.frame.val (Fin.natAdd r j)) = Jets.mk (R := R) e.t d
      ((c.frameChange e l : D) ^ d * (e.t * u) ^ j.val) :=
  Coefficients.jet_of_congruence P B F.prestable.projection c.hj l e.hj c.t e.t u hu
    d j.val _ (z.frame.mem _) (z.jet_val j)

theorem smaller_jet {U : F.prestable.curve.affineOpens} (k : U ≤ c.U)
    (hs : last F ⁻¹ᵁ U.val = ⊤) (j : Fin d) :
    let a := c.shrink k hs
    letI := a.algebra
    a.readJet d (z.frame.val (Fin.natAdd r j)) = Jets.mk (R := R) a.t d (a.t ^ j.val) := by
  let a := c.shrink k hs
  let := a.algebra
  have h₁ : c.frameChange a k = 1 := by
    apply Units.ext
    let w : a.U.val ≤ P c.j := a.hj
    let r := le_inf (le_refl (P c.j)) le_rfl
    change res (w.trans r) (actualOpenFrameTransition P B c.j c.j :
      Γ(F.prestable.curve, P c.j ⊓ P c.j)) = 1
    rw [openCoefficientRestriction_trans r w, RingHom.comp_apply]
    exact (congrArg (res w) (actualOpenFrameTransition_diagonal P B c.j)).trans (map_one _)
  have hu : res (show a.U.val ≤ c.U.val from k) c.t =
      a.t * (1 : Γ(F.prestable.curve, a.U.val)ˣ) := by
    rw [Units.val_one, mul_one]
    rfl
  have h₂ := shifted c a k z 1 hu j
  rw [h₁, Units.val_one, one_pow, one_mul, mul_one] at h₂
  exact h₂

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
